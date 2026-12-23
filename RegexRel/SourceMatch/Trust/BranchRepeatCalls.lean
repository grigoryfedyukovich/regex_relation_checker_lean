module
public import RegexRel.SourceMatch.Trust.BranchFrames
public import RegexRel.SourceMatch.Trust.BranchSpanJoins
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchRepeatCalls
open NestedFrames (Trace Answer Attempt)
open BranchTrace
open ParserFrames (Image)
open ParserReleases (canonical)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)
variable {mir : String}
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def Step (i : Nat) (a : Answer) (res : Option (Answer × ParserFrames.Event)) : Prop :=
  ∀ b e, res = some (b,e) → e.routine = .repeat ∧ e.pos = i ∧
    ∀ t, b = .ok t → ∃ u, a = .ok u ∧ u.next ≤ t.next

theorem after_bound (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (base : Parsed) (b : RustParserRepeat.Bounds)
    (ran : QuantFrames.readQuantifier im p s base.next = some (.bounds b)) :
    Step i (.ok base) (QuantFrames.afterBounds canonical im s i base b) := by
  have later := (BranchSpanJoins.bound_progress im p s base.next b ran).1
  unfold QuantFrames.afterBounds
  rcases look : QuantFrames.readSuffix im s b.next with _|tag
  · intro _ _ h; contradiction
  · cases tag with
    | clear =>
      simp only [Bind.bind,Option.bind_some,QuantFrames.transferred_tree_exact]
      intro ans e h
      cases h
      refine ⟨rfl,rfl,?_⟩
      intro t ht
      cases ht
      exact ⟨base,rfl,later.le⟩
    | unsupported c =>
      simp only [Bind.bind,Option.bind_some,QuantFrames.localFailure,LeafErrorExec.run_exact,FaultReturn.before_default_exact,Option.map_some]
      intro ans e h
      cases h
      exact ⟨rfl,rfl,by intro t ht; contradiction⟩
    | repeated c =>
      simp only [Bind.bind,Option.bind_some,QuantFrames.localFailure,LeafErrorExec.run_exact,FaultReturn.before_default_exact,Option.map_some]
      intro ans e h
      cases h
      exact ⟨rfl,rfl,by intro t ht; contradiction⟩

theorem progress (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (a : Answer) :
    Step i a (QuantFrames.run canonical im p s i a) := by
  have grammar := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  cases a with
  | error e =>
    simp only [QuantFrames.run,grammar]
    intro b ev ran
    cases ran
    exact ⟨rfl,rfl,by intro t h; contradiction⟩
  | ok base =>
    simp only [QuantFrames.run,grammar,show Repetition.canonical.atom.zero = 4 from rfl,
      beq_self_eq_true,guard,Bind.bind,Option.bind_some,QuantFrames.quantifier_exact]
    cases read : Repetition.quant Repetition.canonical p s.state.input base.next with
    | error e =>
      intro b ev ran
      cases ran
      exact ⟨rfl,rfl,by intro t h; contradiction⟩
    | ok value =>
      cases value with
      | none =>
        cases RustParserRecursive.nextChar s.state.input base.next <;>
          intro b ev ran <;> cases ran <;>
          exact ⟨rfl,rfl,by intro t h; cases h; exact ⟨_,rfl,le_rfl⟩⟩
      | some b =>
        exact after_bound im p s i base b (by rw [QuantFrames.quantifier_exact,read])

theorem lift (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (child : Attempt) (valid : AtomOK i child) :
    RepeatOK i (QuantFrames.lift canonical im p s i child) := by
  rcases child with _|⟨a,x⟩
  · exact absent
  · have old := (valid _ _ rfl).1
    simp only [QuantFrames.lift,Bind.bind,Option.bind_some]
    rcases ran : QuantFrames.run canonical im p s i a with _|⟨out,e⟩
    · exact absent
    · obtain ⟨kind,whereAt,adv⟩ := progress im p s i a _ _ ran
      intro answer log result
      cases result
      refine ⟨old.close e (QuantFrames.localHistory e) (by omega) le_rfl (by omega)
        (by simp [FrameOwnership.key,stamp,kind,whereAt,ordinal])
        (clean_other e (by rw [kind]; decide)) ?_,fun _ _ => trivial⟩
      intro t ht
      obtain ⟨u,hu,step⟩ := adv t ht
      exact ⟨u,hu,by omega⟩
end RegexRel.SourceMatch.Trust.BranchRepeatCalls
