module

public import RegexRel.SourceMatch.Trust.ClassPublicationTimeline
public import RegexRel.SourceMatch.Trust.ArenaOwnership

/-! The class handoff carries the checked close's storage and exact
alphabet rows through two state allocations and the compiler's actual
empty-label branch. Only an inserted edge owns the cloned payload. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassCompilerTimeline

open RustNfaArena (Nfa NfaWF Resources Arena ArenaWF labelAdmitted)
open RustNfaBuilderPrimitives (blank)
open RustNfaBuilderAtoms (entryState)
open RustAstAdapter (CheckedSet Expr Span)
open RustCharsetPrimitives (alphabetIntervals u32Max)
open ClassPublicationTimeline (Receipt)
open ClassUnionStorage (Buffer ready)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open RustCharsetNormalize (NumericMember)
open PublicPin (Body pin29194 pin52178 pin52233 pin52317)

def decode (mir : String) : Bool :=
  ClassPublicationTimeline.decode mir &&
  [pin29194,pin52178,pin52233,pin52317].all (·.check (Artifact.rows mir)) &&
  (ArenaOwnership.decode mir).isSome && (Compiler.decode mir).isSome

theorem decoded {mir : String} (ok : decode mir = true) :
    ClassPublicationTimeline.decode mir = true ∧
      (∀ b ∈ [pin29194,pin52178,pin52233,pin52317], PublicPin.Bound b (Artifact.rows mir)) ∧
      ∃ program, Compiler.decode mir = some program := by
  simp only [decode,Bool.and_eq_true,List.all_eq_true,PublicPin.Body.check_iff,
    Option.isSome_iff_exists] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.2⟩

private theorem universe_end (alphabet : Alphabet) (v : Nat)
    (inDomain : NumericMember (alphabetIntervals alphabet) v) : v ≤ 0x10FFFF := by
  obtain ⟨row,belongs,_,upper⟩ := inDomain
  cases alphabet <;> simp [alphabetIntervals] at belongs
  · subst row; exact upper.trans (by decide)
  · rcases belongs with rfl | rfl <;> exact upper.trans (by decide)

theorem publish_label (ops : SetPrimitive.Image mir) (norm : ClassMatch.Normalization.Image mir)
    (alphabet : Alphabet) (inverted : Bool) (raw rows : List Interval) (shape : ready raw)
    (returned : CharsetMatch.publish ops.program norm.program norm.classes.program
      norm.classes.sh.program alphabet inverted raw = some (.ok rows)) :
    ∃ label : CheckedSet, label.val = rows ∧ labelAdmitted label = true := by
  obtain ⟨actual,computed,_,ordered,_,_⟩ :=
    CharsetMatch.published_membership ops norm alphabet inverted raw shape.1 shape.2
  have same := Except.ok.inj (Option.some.inj (computed.symm.trans returned))
  subst actual
  refine ⟨⟨rows,ordered.1,ordered.separated⟩,rfl,?_⟩
  apply List.all_eq_true.mpr
  intro row belongs
  simp only [decide_eq_true_eq]
  have upperMember : NumericMember rows row.hi :=
    ⟨row,belongs,ordered.1 row belongs,Nat.le_refl _⟩
  rw [CharsetMatch.publish_captured] at returned
  cases inverted with
  | false =>
    have short := (MatchRelA3Charset.normalized_interval_count raw shape.1 shape.2).trans_lt
      (show 2^32 < 2^64 by decide)
    rw [ite_eq_right Bool.false_ne_true, MatchRelA3Charset.captured_clip_exact _ _ short] at returned
    have same := Except.ok.inj (Option.some.inj returned)
    rw [← same] at upperMember
    exact universe_end alphabet _ ((RustCharsetIntersection.intersection_result u32Max raw
      (alphabetIntervals alphabet) shape.1 (RustCharsetAlphabet.alphabet_bounded alphabet) shape.2
      (RustCharsetPrimitives.universe_exact alphabet).1).2.2.2.2.2 _ |>.mp upperMember).2
  | true =>
    rw [ite_eq_left rfl, MatchRelA3Charset.captured_complement_exact _ _] at returned
    have same := Except.ok.inj (Option.some.inj returned)
    rw [← same] at upperMember
    exact universe_end alphabet _ ((RustCharsetSubtract.subtract_numeric u32Max
      (alphabetIntervals alphabet) raw (RustCharsetAlphabet.alphabet_headroom alphabet) shape.1
      (RustCharsetPrimitives.universe_exact alphabet).1 shape.2).2.2.2 _ |>.mp upperMember).1

theorem closing_label (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i stop : Nat) (rows : List Interval)
    (finished : (ClassPublicationTimeline.run im a policy budget s i).output =
      .ok (.ok (ClassPublicationStorage.published rows,stop))) :
    ∃ label : CheckedSet, label.val = rows ∧ labelAdmitted label = true := by
  have prior := (ClassPublicationTimeline.published_iff im a policy budget s i stop rows).mp finished
  have rawShape := (ClassUnionBudget.run_invariant im a policy budget s i).1
  let base := im.base.base
  let bracket := ClassAllocationPrefix.entries im.base.program base.norm.classes.sh.esc policy s i
  let union := (ClassUnionBudget.run im a policy budget s i).meter
  change ready union.retained.rows at rawShape
  have out := prior.1
  change (do
    let () ← union.result
    return (do
      let close ← bracket.scan.ending
      match CharsetMatch.publish base.ops.program base.norm.program base.norm.classes.program
        base.norm.classes.sh.program policy.alphabet bracket.inverted union.retained.rows with
      | some (.ok ranges) => .ok (ranges,close)
      | _ => .error (ParserSites.abortAt s.state.input i))) = _ at out
  cases unionStatus : union.result with
  | error => simp [unionStatus,Bind.bind,Except.bind] at out
  | ok completed =>
    cases completed
    cases scannerStatus : bracket.scan.ending with
    | error => simp [unionStatus,scannerStatus,Bind.bind,Except.bind,Pure.pure,Except.pure] at out
    | ok close =>
      simp only [unionStatus,scannerStatus,Bind.bind,Except.bind,Pure.pure,Except.pure] at out
      split at out
      · rename_i actual called
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (Except.ok.inj out))
        exact publish_label base.ops base.norm policy.alphabet bracket.inverted _ _ rawShape called
      · cases out

def graph (arena : Arena) (label : CheckedSet) : Nfa :=
  ⟨arena ++ [entryState (.label label) (arena.length + 1),blank],arena.length,arena.length + 1⟩

theorem build_class {mir : String} {program : Compiler.Program} (checked : Compiler.decode mir = some program)
    (rs : Resources) (arena : Arena) (label : CheckedSet) (span : Span) (shape : ArenaWF rs arena)
    (admitted : labelAdmitted label = true)
    (envelope : RustNfaCompile.BuildEnvelope rs arena (.charSet label span)) :
    Compiler.buildFrom program rs arena (.charSet label span) = some (graph arena label) ∧
      NfaWF rs (graph arena label) ∧
      ∀ id < arena.length, RustNfaArena.readState (graph arena label).states id =
        RustNfaArena.readState arena id := by
  obtain ⟨slots,word,edges⟩ := envelope
  simp only [RustNfaCompile.stateCost,RustNfaCompile.edgeCost,RustNfaCompile.plan] at slots word edges
  have room : RustNfaBuilderAtoms.needsEdge (.label label) = true →
      RustNfaArena.edgeCount arena < rs.edgeSlots := by
    intro needs
    have nonempty : label.val.isEmpty = false := by
      simpa [RustNfaBuilderAtoms.needsEdge] using needs
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at edges
    omega
  have built := RustNfaBuilderAtoms.build_contract rs arena (.label label) shape slots word room admitted
  rw [Compiler.build_from_exact checked]
  have accepted : (RustNfaCompile.plan rs.wordMax (.charSet label span)).admitted = true ∧
      (RustNfaCompile.plan rs.wordMax (.charSet label span)).depth ≤ 1 ∧
      RustNfaArena.checkArena rs arena = true ∧
      RustNfaCompile.BuildEnvelope rs arena (.charSet label span) :=
    ⟨by simpa only [RustNfaCompile.plan] using admitted,
      by simp only [RustNfaCompile.plan, Nat.le_refl],
      (RustNfaArena.checkArena_iff _ _).mpr shape,by
        simpa only [RustNfaCompile.BuildEnvelope,RustNfaCompile.stateCost,
          RustNfaCompile.edgeCost,RustNfaCompile.plan] using And.intro slots (And.intro word edges)⟩
  unfold RustNfaCompile.buildFrom
  simp only [RustNfaCompile.plan]
  simp only [RustNfaCompile.build,ite_eq_left accepted,RustNfaBuilderAtoms.buildAtom,
    RustNfaBuilderAtoms.kindOf]
  exact built

/-- Label ownership follows the transition branch. State and transition
row bytes include the initial four-slot buffers for these two element
layouts. The borrowed AST remains owned by its caller. -/
def bytes (ast : Buffer) : Nat × Nat × Nat :=
  let clone := (ClassPublicationStorage.transitionCopy ast).bytes
  let states := SourceRelation.Checked.NativeTarget.grow
    (SourceRelation.Checked.NativeTarget.grow 0 1 4) 2 4 * SourceRelation.Checked.NativeTarget.pair.bytes
  let edges := if ast.rows.isEmpty then 0 else
    SourceRelation.Checked.NativeTarget.grow 0 1 4 * SourceRelation.Checked.NativeTarget.transition.bytes
  (ast.bytes + states + clone, ast.bytes + states + clone + edges, states + edges + clone)

theorem retained_graph_bytes (label : CheckedSet) :
    (bytes (ClassPublicationStorage.published label.val)).2.2 =
      192 + (if (graph [] label).states[0]?.any (fun s => !s.transitions.isEmpty) then 128 else 0) +
        8 * label.val.length := by
  unfold bytes
  cases empty : label.val.isEmpty <;>
    simp [empty,graph,entryState,blank,ClassPublicationStorage.published,
      ClassPublicationStorage.transitionCopy,Buffer.bytes,SourceRelation.Checked.NativeTarget.grow,
      SourceRelation.Checked.NativeTarget.pair,SourceRelation.Checked.NativeTarget.transition]

theorem compile_published {mir : String} {program : Compiler.Program}
    (checked : Compiler.decode mir = some program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (budget : Nat) (s : ClassRoute.Ready)
    (i stop : Nat) (rows : List Interval)
    (finished : (ClassPublicationTimeline.run im a policy budget s i).output =
      .ok (.ok (ClassPublicationStorage.published rows,stop)))
    (rs : Resources) (span : Span) (slots : 2 ≤ rs.stateSlots) (word : 2 ≤ rs.wordMax)
    (edgeRoom : (if rows.isEmpty then 0 else 1) ≤ rs.edgeSlots) :
    ∃ label : CheckedSet, label.val = rows ∧
      Compiler.fromExpr program rs (.charSet label span) = some (graph [] label) ∧
      NfaWF rs (graph [] label) ∧
      (RustNfaArena.readTransition (graph [] label).states 0 0 =
        if rows.isEmpty then none else some ⟨label,1⟩) := by
  obtain ⟨label,same,admitted⟩ := closing_label im a policy budget s i stop rows finished
  have shape : ArenaWF rs [] := (RustNfaArena.checkArena_iff _ _).mp (by simp
    [RustNfaArena.checkArena,RustNfaArena.edgeCount])
  have room : RustNfaCompile.BuildEnvelope rs [] (.charSet label span) := by
    simpa [RustNfaCompile.BuildEnvelope,RustNfaCompile.stateCost,RustNfaCompile.edgeCost,
      RustNfaCompile.plan,RustNfaArena.edgeCount,same] using And.intro slots (And.intro word edgeRoom)
  obtain ⟨built,wf,_⟩ := build_class checked rs [] label span shape admitted room
  have output : Compiler.fromExpr program rs (.charSet label span) = some (graph [] label) := by
    unfold Compiler.fromExpr
    rw [built,Compiler.decoded_canonical checked]
    rfl
  refine ⟨label,same,output,wf,?_⟩
  simp only [graph,List.nil_append,List.length_nil,Nat.zero_add,entryState,same]
  cases rows.isEmpty <;> rfl

end RegexRel.SourceMatch.Trust.ClassCompilerTimeline
