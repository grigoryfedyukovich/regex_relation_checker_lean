module

public import RegexRel.SourceMatch.BuildWrites
public import RegexRel.MatchRelC2AnchorErasure
public import RegexRel.MatchRelA3CharsetConstructRefine

/-!
# from_expr, recursive build and label construction

An allocation witness is the address observed by the one-element box
checks. No alias test or address comparison crosses two such calls.
The representative below models the bits tested locally, never a shared
backing allocation. The vector operations require fresh, live storage.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Build

open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustAstAdapter (Expr CheckedSet)
open MatchRelC2Compile
open MatchRelA3Charset

structure Box where
  address : UInt64
  aligned : address &&& (intervalBox.alignment - 1) = 0
  nonnull : address ≠ 0

def witness : Box := ⟨4, by decide, by decide⟩

def literal (box : Box) (ch : Scalar) : CheckedSet :=
  let intervals := (pinnedSingleton.run pinnedInterval intervalBox id (some box.address) ch ch).toOption.getD []
  ⟨intervals, by
    dsimp [intervals]
    rw [graph_literal_call ch box.address box.aligned box.nonnull]
    exact (RustNfaBuilderAtoms.literalLabel ch).property⟩

theorem literal_eq (box : Box) (ch : Scalar) :
    literal box ch = RustNfaBuilderAtoms.literalLabel ch := by
  apply Subtype.ext
  simp only [literal, graph_literal_call ch box.address box.aligned box.nonnull]
  rfl

def cloned (label : CheckedSet) : CheckedSet :=
  ⟨(pinnedVectorCalls.cloneSet label.val).getD [], by
    rw [(pinned_empty_clone_and_test label.val).2.1]
    exact label.property⟩

theorem cloned_eq (label : CheckedSet) : cloned label = label := by
  apply Subtype.ext
  simp [cloned, (pinned_empty_clone_and_test label.val).2.1]

theorem is_empty_eq (label : CheckedSet) :
    pinnedVectorCalls.emptyTest label.val = some label.val.toArray.isEmpty := by
  rw [List.isEmpty_toArray]
  exact (pinned_empty_clone_and_test label.val).2.2

/-- For atom variants execute the captured constructor before passing
the owned label to transition. Other arms use the same child callback. -/
def dispatch (box : Box) (recur : Trace.TracedBuilder) : Trace.TracedBuilder :=
  fun rs storage expr =>
  match expr with
  | .literal ch _ =>
    Trace.atom pinnedBuilder.literal pinnedBuilder.primitives storage (.label (literal box ch))
  | .charSet label _ =>
    Trace.atom pinnedBuilder.charset pinnedBuilder.primitives storage (.label (cloned label))
  | _ => Trace.node pinnedBuilder recur rs storage expr

theorem dispatch_eq (box : Box) (recur : Trace.TracedBuilder) :
    dispatch box recur = Trace.node pinnedBuilder recur := by
  funext rs storage expr
  cases expr <;> simp [dispatch, Trace.node, literal_eq, cloned_eq]

/-- As in the captured trace, the guards delimit the domain in which
the source call has a normal-return witness. -/
def invoke (box : Box) : Nat → Trace.TracedBuilder
  | 0, _, _, _ => none
  | fuel + 1, rs, storage, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
        (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
        RustNfaArena.checkArena rs storage.arena = true ∧
        RustNfaCompile.BuildEnvelope rs storage.arena expr then
      dispatch box (invoke box fuel) rs storage expr
    else none

theorem invoke_eq (box : Box) (fuel : Nat) :
    invoke box fuel = Trace.build pinnedBuilder fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext rs storage expr
    rw [invoke, dispatch_eq, ih, Trace.build]

def materialize {rs : Resources} (finished : Trace.Fragment rs) : Option Nfa :=
  (replay (writes finished.storage.history)).map
    (fun rows => ⟨rows.toList.map unpackRow, finished.start, finished.accept⟩)

theorem materialize_eq {rs : Resources} (finished : Trace.Fragment rs) :
    materialize finished = some finished.graph := by
  simp [materialize, replay_exact, unpack_pack, Trace.Fragment.graph]

def fromExpr (box : Box) (rs : Resources) (expr : Expr) : Option Nfa :=
  (invoke box (RustNfaCompile.plan rs.wordMax expr).depth rs (.initial rs) expr).bind materialize

theorem fromExpr_eq (box : Box) (rs : Resources) (expr : Expr) :
    fromExpr box rs expr = RustNfaCompile.fromExpr rs expr := by
  rw [fromExpr, invoke_eq, ← linked_compile_exact, ← Trace.pinned_root_erases]
  change (Trace.buildFrom pinnedBuilder rs (.initial rs) expr).bind materialize = _
  cases Trace.buildFrom pinnedBuilder rs (.initial rs) expr with
  | none => rfl
  | some finished => exact materialize_eq finished

def run (rs : Resources) (tree : Parsed) : Option Nfa := fromExpr witness rs tree.expr

theorem run_eq (rs : Resources) (tree : Parsed) :
    run rs tree = RustNfaCompile.fromExpr rs (RustParserAnchors.eraseAnchors tree.expr) := by
  rw [run, fromExpr_eq, MatchRelC2AnchorErasure.from_expr_anchor_erasure]

end RegexRel.SourceMatch.Build
