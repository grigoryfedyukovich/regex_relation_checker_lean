import RegexRel.OneReader.WorkerWorld

/-! The terminal paths of the captured timed worker. Each path returns the
exact result and retains the elapsed reads and destructor calls in execution
order. Terminal drops also retire their places in the final store. -/
namespace RegexRel.OneReader.TimedWorker

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The worker's return value, clock reads and trace, followed by its subset,
seen set and candidate slots. -/
def observeExit (s : Store) : (Val × Nat × List Val) × Val × Val × Val :=
  (observe s, s 7, s 8, s 37)

@[local simp] private theorem read_set_same (s : Store) (slot : Nat) (v : Val) :
    s.set slot v slot = v := by simp [Store.set]

@[local simp] private theorem read_set_other (s : Store) {slot readSlot : Nat}
    (v : Val) (other : readSlot ≠ slot) : s.set slot v readSlot = s readSlot := by
  simp [Store.set, other]

private theorem run_step {w : World} {fuel pc : Nat} {s : Store} {c : Code}
    (located : code[pc]? = some c) (live : c.last ≠ .ret)
    {step : Option (Nat × Store)} (moved : advance w c s = step) :
    run w code (fuel + 1) pc s = step.bind fun (next, t) => run w code fuel next t := by
  rw [← moved]
  simp [run, located, live, advance, Option.bind_assoc]

private theorem run_return (w : World) (fuel : Nat) (s : Store) :
    run w code (fuel + 1) 49 s = some s := rfl

local macro "exitBlock" : tactic => `(tactic|
  (rewrite [run_step]
   case located => rfl
   case live => decide
   case moved =>
     simp [advance, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put,
       End.next, dropArgs, finishDrop, truth, loc, arg, call, copy, borrow, read, make, result, *]
     <;> rfl
   simp only [Option.bind_none, Option.bind_some]))

local macro "exitReturn" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [run_return]
   simp [observeExit, observe, expected, finish, BaseReport.outcomeValue, BaseReport.statusValue,
     BaseReport.optionValue, List.append_assoc, $h,*]))

/-- Timeout reads elapsed time again after the deadline check, and then
drops the seen set and the current subset. -/
theorem timedTimeoutRetired (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (fuel : Nat) :
    (run (world m a) code (fuel + 7) 16 s).map observeExit =
      some (expected (timeout a st), .released, .released, s 37) := by
  obtain ⟨subject, started, subset, seen, generated, count, log⟩ := frame
  iterate 6 exitBlock
  exitReturn [timeout, count, log]

/-- State-limit retirement includes the new subset that could not be
inserted. The elapsed sample precedes its drop. -/
theorem timedLimitRetired (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (candidate : Key) (held : s 37 = vec candidate) (fuel : Nat) :
    (run (world m a) code (fuel + 7) 27 s).map observeExit =
      some (expected (limit a st candidate), .released, .released, .released) := by
  obtain ⟨subject, started, subset, seen, generated, count, log⟩ := frame
  iterate 6 exitBlock
  exitReturn [limit, count, log]

/-- At end of input the elapsed observation is made before acceptance. The
accepting path owns both the original subject and the relation label. The
required blocks depend on the result of the acceptance call. -/
theorem timedEndRetiredByAcceptance (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (fuel : Nat) :
    (run (world m a) code (fuel + (match m.accept st.subset with
      | none => 4
      | some false => 10
      | some true => 12)) 13 s).map observeExit =
      (final m a st).map (fun o => (expected o, .released, .released, s 37)) := by
  obtain ⟨subject, started, subset, seen, generated, count, log⟩ := frame
  cases accepted : m.accept st.subset with
  | none =>
    simp only [accepted]
    iterate 4 exitBlock
    simp [final, accepted]
  | some b =>
    cases b with
    | false =>
      simp only [accepted]
      iterate 9 exitBlock
      exitReturn [final, accepted, count, log]
    | true =>
      simp only [accepted]
      iterate 11 exitBlock
      exitReturn [final, accepted, count, log]

/-- Twelve blocks suffice for any acceptance result. -/
theorem timedEndRetired (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (fuel : Nat) :
    (run (world m a) code (fuel + 12) 13 s).map observeExit =
      (final m a st).map (fun o => (expected o, .released, .released, s 37)) := by
  cases accepted : m.accept st.subset with
  | none =>
    simpa [accepted] using timedEndRetiredByAcceptance m a st s frame (fuel + 8)
  | some b =>
    cases b with
    | false =>
      simpa [accepted] using timedEndRetiredByAcceptance m a st s frame (fuel + 2)
    | true =>
      simpa [accepted] using timedEndRetiredByAcceptance m a st s frame fuel

/-- The result and trace used by the worker loop on timing refusal. -/
theorem timedTimeout (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (fuel : Nat) :
    (run (world m a) code (fuel + 7) 16 s).map observe = some (expected (timeout a st)) := by
  simpa [Option.map_map, Function.comp_def, observeExit] using
    congrArg (Option.map Prod.fst) (timedTimeoutRetired m a st s frame fuel)

/-- The result and trace used by the worker loop on state-limit refusal. -/
theorem timedLimit (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (candidate : Key) (held : s 37 = vec candidate) (fuel : Nat) :
    (run (world m a) code (fuel + 7) 27 s).map observe = some (expected (limit a st candidate)) := by
  simpa [Option.map_map, Function.comp_def, observeExit] using
    congrArg (Option.map Prod.fst) (timedLimitRetired m a st s frame candidate held fuel)

/-- The result and trace used by the worker loop once the iterator ends. -/
theorem timedEnd (m : Ops) (a : Args) (st : State) (s : Store)
    (frame : Frame a st s) (fuel : Nat) :
    (run (world m a) code (fuel + 12) 13 s).map observe = (final m a st).map expected := by
  simpa [Option.map_map, Function.comp_def, observeExit] using
    congrArg (Option.map Prod.fst) (timedEndRetired m a st s frame fuel)

end RegexRel.OneReader.TimedWorker
