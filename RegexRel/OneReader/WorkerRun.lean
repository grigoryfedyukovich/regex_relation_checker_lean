import RegexRel.OneReader.WorkerLoop

/-! A loaded worker runs the checked lowering and projects its return value,
clock cursor, and recorded events. -/
namespace RegexRel.OneReader.TimedWorker

theorem timedRun (m : Ops) (a : Args) (graph alpha repeats dots : Val) (k : Nat)
    (enough : fuel a.subject ≤ k) :
    (run (world m a) code k 0 (enter graph a alpha repeats dots)).map observe =
      (execute m a).map expected := by
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le enough
  have kEq : k = (loopFuel a.subject.toList + extra) + 9 := by
    rw [eq, fuel, Nat.add_right_comm]
  rw [kEq]
  apply timedEntry
  intro key s _ frame
  exact timedLoop m a a.subject.toList (initial key) s _ frame (Nat.le_add_right ..)

def invoke (image : Array String) (m : Ops) (a : Args) (graph alpha repeats dots : Val) :
    Option (Val × Nat × List Val) :=
  if check image then
    (compileTyped localType capture.text).bind fun lowered =>
      (run (world m a) lowered (fuel a.subject) 0 (enter graph a alpha repeats dots)).map observe
  else none

theorem invoke_exact {image : Array String} (ok : check image = true)
    (m : Ops) (a : Args) (graph alpha repeats dots : Val) :
    invoke image m a graph alpha repeats dots = (execute m a).map expected := by
  simp only [invoke, ok, ↓reduceIte, check_compile ok, Option.bind_some]
  exact timedRun m a graph alpha repeats dots _ (Nat.le_refl _)

end RegexRel.OneReader.TimedWorker
