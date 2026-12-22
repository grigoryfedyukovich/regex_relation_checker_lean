module

public import RegexRel.SourceMatch.Trust.BuilderDispatch
public import RegexRel.SourceMatch.Trust.AtomBlocks
public import RegexRel.SourceMatch.Trust.SequenceBlocks
public import RegexRel.SourceMatch.Trust.RepeatBlocks

/-! A single recursive builder over one library image. No reference
builder or graph is passed as a child. The resource preflight, logical
arena primitives, typed pointer service and library operations retain
their respective contracts. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ThompsonBlocks

open RustNfaArena
open RustAstAdapter (Expr)
open BuilderDispatch (Memory)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

structure Image (mir : String) where
  main : BuilderDispatch.Image mir
  atoms : AtomBlocks.Program
  leafCode : AtomBlocks.decode mir = some atoms
  lists : SequenceBlocks.Program
  listCode : SequenceBlocks.decode mir = some lists
  counts : RepeatBlocks.Program
  repeatCode : RepeatBlocks.decode mir = some counts

def load (mir : String) : Option (Image mir) := do
  let main ← BuilderDispatch.load mir
  match ha : AtomBlocks.decode mir, hs : SequenceBlocks.decode mir, hr : RepeatBlocks.decode mir with
  | some atoms, some lists, some counts => return ⟨main,atoms,ha,lists,hs,counts,hr⟩
  | _,_,_ => none

variable {mir : String}

def handlers (im : Image mir) : BuilderDispatch.Handlers where
  leaf := AtomBlocks.leaf im.atoms
  concat := SequenceBlocks.concat im.lists
  alt := SequenceBlocks.alt im.lists
  copies := RepeatBlocks.run im.counts

theorem arms (im : Image mir) : BuilderDispatch.Refines (handlers im) := by
  constructor
  · intro rs a loc
    exact AtomBlocks.leaf_exact im.leafCode rs a (.empty loc) .epsilon rfl
  · intro rs a loc
    exact AtomBlocks.leaf_exact im.leafCode rs a (.anchorStart loc) .epsilon rfl
  · intro rs a loc
    exact AtomBlocks.leaf_exact im.leafCode rs a (.anchorEnd loc) .epsilon rfl
  · intro rs a c loc
    exact AtomBlocks.leaf_exact im.leafCode rs a (.literal c loc)
      (.label (RustNfaBuilderAtoms.literalLabel c)) rfl
  · intro rs a set loc
    exact AtomBlocks.leaf_exact im.leafCode rs a (.charSet set loc) (.label set) rfl
  · intro b rs a cs
    simp only [handlers,SequenceBlocks.admitted im.listCode,SequenceBlocks.concat_exact]
  · intro b rs a cs
    simp only [handlers,SequenceBlocks.admitted im.listCode,SequenceBlocks.alt_exact]
  · intro b rs a e lo hi
    simp only [handlers,RepeatBlocks.admitted im.repeatCode,RepeatBlocks.run_exact]

def run (im : Image mir) (m : Memory) (rs : Resources) (e : Expr) : Option Nfa :=
  BuilderDispatch.fromExpr im.main m (handlers im) rs e

theorem all_arenas (im : Image mir) {m : Memory} (valid : m.Valid)
    (rs : Resources) (a : Arena) (e : Expr) :
    BuilderDispatch.build im.main m (handlers im) (RustNfaCompile.plan rs.wordMax e).depth rs a e =
      RustNfaCompile.buildFrom rs a e := by
  rw [BuilderDispatch.recursive im.main valid (arms im)]
  exact Compiler.build_from_exact im.main.checked rs a e

theorem run_exact (im : Image mir) {m : Memory} (valid : m.Valid) (rs : Resources) (e : Expr) :
    run im m rs e = RustNfaCompile.fromExpr rs e :=
  BuilderDispatch.exact_graph im.main valid (arms im) rs e

theorem language (im : Image mir) {m : Memory} (valid : m.Valid) (rs : Resources) (e : Expr)
    (admitted : RustNfaCompile.SourceAdmissible rs.wordMax e)
    (room : RustNfaCompile.BuildEnvelope rs [] e) :
    ∃ output, run im m rs e = some output ∧ ∃ wf : NfaWF rs output,
      output.states.length = RustNfaCompile.stateCost rs.wordMax e ∧
      edgeCount output.states = RustNfaCompile.edgeCost rs.wordMax e ∧
      ∀ word, (interpret output wf).Accepts word ↔ word ∈ e.denote := by
  rw [run_exact im valid]
  exact RustNfaCompile.from_expr_contract rs e admitted room

end RegexRel.SourceMatch.Trust.ThompsonBlocks
