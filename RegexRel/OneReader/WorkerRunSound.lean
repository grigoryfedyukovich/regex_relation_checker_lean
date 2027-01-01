import RegexRel.OneReader.WorkerRun

/-! A successful return is sound independently of the fuel supplied. -/
namespace RegexRel.OneReader.TimedWorker

theorem timedRun_sound {m : Ops} {a : Args} {graph alpha repeats dots : Val} {k : Nat}
    {s : Store}
    (ran : run (world m a) code k 0 (enter graph a alpha repeats dots) = some s) :
    ∃ output, execute m a = some output ∧ observe s = expected output := by
  have exactResult :=
    timedRun m a graph alpha repeats dots (k + fuel a.subject) (Nat.le_add_left ..)
  rw [run_add_fuel ran (fuel a.subject), Option.map_some] at exactResult
  cases result : execute m a with
  | none => simp [result] at exactResult
  | some output => exact ⟨output, rfl, Option.some.inj (by simpa [result] using exactResult)⟩

end RegexRel.OneReader.TimedWorker
