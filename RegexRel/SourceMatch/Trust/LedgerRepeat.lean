module
public import RegexRel.SourceMatch.Trust.QuantFrames
public import RegexRel.SourceMatch.Trust.NestedLedger

/-! Match the repeat machine's actual exit, moves and drops to the
independent ledger. A failed atom has not installed the repeat owner. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedLedger
open ParserFrames (Image)
open ParserReleases (canonical)
open NestedFrames (Attempt Trace Answer)
open QuantFrames (run finish localHistory lift afterBounds)
open RegexSourceLanguage (Policy)
variable {mir : String}
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def repeatView (r : Option (Answer × ParserFrames.Event)) : Attempt :=
  r.map (fun (x,e) => (x,⟨[e],localHistory e⟩))

theorem bound_return (im : Image mir) (s : ClassRoute.Ready) (i : Nat)
    (base : RustParserRecursive.Parsed) (bound : RustParserRepeat.Bounds) :
    Valid (repeatView (afterBounds canonical im s i base bound)) := by
  unfold afterBounds
  cases look : QuantFrames.readSuffix im s bound.next with
  | none => exact vacant
  | some tag =>
    cases tag with
    | clear =>
      cases tree : QuantFrames.transferredTree im s base bound with
      | none => simp only [Bind.bind,Option.bind_some,tree]; exact vacant
      | some t =>
        simp only [Bind.bind,Option.bind_some,tree]
        exact recorded (Aligned.row rfl rfl (by simp))
    | unsupported c =>
      simp only [Bind.bind,Option.bind_some,QuantFrames.localFailure,LeafErrorExec.run_exact,FaultReturn.before_default_exact,Option.map_some]
      apply recorded; exact Aligned.row rfl rfl (by simp)
    | repeated c =>
      simp only [Bind.bind,Option.bind_some,QuantFrames.localFailure,LeafErrorExec.run_exact,FaultReturn.before_default_exact,Option.map_some]
      apply recorded; exact Aligned.row rfl rfl (by simp)

theorem repeat_return (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (answer : Answer) :
    Valid (repeatView (run canonical im p s i answer)) := by
  have grammar := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  cases answer with
  | error e =>
    simp only [run,grammar]
    exact recorded (Aligned.row rfl rfl (by simp))
  | ok base =>
    simp only [run,grammar,show Repetition.canonical.atom.zero = 4 from rfl,beq_self_eq_true,
      guard,Bind.bind,Option.bind_some,QuantFrames.quantifier_exact]
    cases result : Repetition.quant Repetition.canonical p s.state.input base.next with
    | error e => exact recorded (Aligned.row rfl rfl (by simp))
    | ok value =>
      cases value with
      | none =>
        cases RustParserRecursive.nextChar s.state.input base.next <;>
          exact recorded (Aligned.row rfl rfl (by simp))
      | some b => exact bound_return im s i base b

theorem lifted (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (child : Attempt) (valid : Valid child) :
    Valid (lift canonical im p s i child) := by
  rcases child with _|⟨answer,log⟩
  · exact vacant
  · have ok := repeat_return im p s i answer
    rw [QuantFrames.lift]
    dsimp only [Bind.bind,Option.bind_some]
    rcases h : run canonical im p s i answer with _|⟨out,e⟩
    · exact vacant
    · rw [h] at ok
      exact recorded ((valid _ _ rfl).join (ok _ _ rfl))

end RegexRel.SourceMatch.Trust.NestedLedger
