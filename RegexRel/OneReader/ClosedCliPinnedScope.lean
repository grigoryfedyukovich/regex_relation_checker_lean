import RegexRel.OneReader.ClosedCliPinned
import RegexRel.OneReader.ClosedCliScope
import RegexRel.OneReader.ClosedCliRun

/-! One checked whole-body entry. A prepared promotion store and named
service world can be installed by the concrete ordinary CLI adapter. -/

namespace RegexRel.OneReader.ClosedCli
open RelationCli (runnerBody runnerCode)

def runScoped (cli : Array String) (services : Bool → World) (prepare : Store → Option Store)
    (localFile : Bool) (fuel : Nat) (seed : Store) (argument : Val) : Option Store := do
  guard (runnerBody.check cli && !localFile)
  let json ← mode argument
  let frame ← prepare seed
  let code ← compile runnerBody.capture.text
  run (services json) code fuel 0 (frame.set 1 argument)

theorem runScoped_refuses_scope {cli services prepare localFile fuel seed argument}
    (outside : mode argument = none) :
    runScoped cli services prepare localFile fuel seed argument = none := by
  unfold runScoped
  rw [outside]
  cases (runnerBody.check cli && !localFile) <;> rfl

theorem runScoped_refuses_local {cli services prepare fuel seed argument} :
    runScoped cli services prepare true fuel seed argument = none := by
  simp [runScoped,guard]

theorem runScoped_refuses_image {cli services prepare localFile fuel seed argument}
    (bad : runnerBody.check cli = false) :
    runScoped cli services prepare localFile fuel seed argument = none := by
  simp [runScoped,guard,bad]

theorem runScoped_eq {cli services prepare fuel seed argument json frame}
    (gate : runnerBody.check cli = true) (typed : mode argument = some json)
    (ready : prepare seed = some frame) :
    runScoped cli services prepare false fuel seed argument =
      run (services json) runnerCode fuel 0 (frame.set 1 argument) := by
  simp only [runScoped,guard,gate,Bool.not_false,Bool.and_self,ite_true,typed,ready,
    ReportHelpers.CheckedBody.compiled gate,Bind.bind,Option.bind_some]
  rfl

theorem runScoped_success {cli services prepare localFile fuel seed argument t}
    (success : runScoped cli services prepare localFile fuel seed argument = some t) :
    runnerBody.check cli = true ∧ localFile = false ∧
      ∃ json frame, mode argument = some json ∧ prepare seed = some frame ∧
        run (services json) runnerCode fuel 0 (frame.set 1 argument) = some t := by
  have gate : runnerBody.check cli = true := by
    cases h : runnerBody.check cli
    · rw [runScoped_refuses_image h] at success
      contradiction
    · rfl
  cases localFile with
  | true => rw [runScoped_refuses_local] at success; contradiction
  | false =>
    cases typed : mode argument with
    | none => rw [runScoped_refuses_scope typed] at success; contradiction
    | some json =>
      cases ready : prepare seed with
      | none =>
        simp only [runScoped,guard,gate,Bool.not_false,Bool.and_self,ite_true,typed,ready,
          Bind.bind,Option.bind_some,Option.bind_none] at success
        contradiction
      | some frame =>
        exact ⟨gate,rfl,json,frame,rfl,rfl,(runScoped_eq gate typed ready).symm.trans success⟩


/-- Compose proof evidence for an initial portion and a returned suffix.
The scoped evaluator still executes the captured body once from bb0. -/
theorem runScoped_of_prefix {cli services prepare seed argument json frame
    steps point reached remaining total out}
    (gate : runnerBody.check cli = true) (typed : mode argument = some json)
    (ready : prepare seed = some frame)
    (started : Prefix (services json) runnerCode steps 0 (frame.set 1 argument) point reached)
    (returned : run (services json) runnerCode remaining point reached = some out)
    (within : steps + remaining ≤ total) :
    runScoped cli services prepare false total seed argument = some out := by
  rw [runScoped_eq gate typed ready]
  exact started.spliceWithin returned within

end RegexRel.OneReader.ClosedCli
