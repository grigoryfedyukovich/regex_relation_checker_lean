import RegexRel.OneReader.WorkerExit

/-! Run the timed worker loop with a bound of sixteen blocks per remaining
scalar and fourteen blocks for the iterator's final observation and exit. -/
namespace RegexRel.OneReader.TimedWorker

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- The iterator and configuration are live at every visit to bb9. -/
structure LoopFrame (a : Args) (st : State) (word : List Char) (s : Store) : Prop where
  values : Frame a st s
  deadline : s 5 = .nat (a.deadline * 1000000)
  configRef : s 3 = .ref 90 []
  config : ∃ alpha repeats dots, s 90 = .node "Config" [alpha,.nat a.cap,.nat a.deadline,repeats,dots]
  iterator : s 16 = chars word

def loopFuel (word : List Char) : Nat := 16 * word.length + 14

def fuel (input : String) : Nat := loopFuel input.toList + 9

@[local simp] private theorem setSame (s : Store) (i : Nat) (v : Val) :
    s.set i v i = v := by simp [Store.set]

@[local simp] private theorem setOther (s : Store) (i j : Nat) (v : Val) (different : j ≠ i) :
    s.set i v j = s j := by simp [Store.set, different]

private theorem runStep {w : World} {fuel pc : Nat} {s : Store} {c : Code}
    (located : code[pc]? = some c) (live : c.last ≠ .ret)
    {step : Option (Nat × Store)} (moved : advance w c s = step) :
    run w code (fuel + 1) pc s = step.bind fun (next, t) => run w code fuel next t := by
  rw [← moved]
  simp [run, located, live, advance, Option.bind_assoc]

local macro "workerBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rewrite [runStep]
   case located => rfl
   case live => decide
   case moved =>
     simp [advance, loc, arg, call, copy, borrow, read, make, result, assignAll, End.next,
       Arg.eval, Rhs.eval, load, store, locate, walk, sub, put, dropArgs, finishDrop,
       truth, binaryValue, binary, $h,*, *]
     <;> rfl
   simp only [Option.bind_none, Option.bind_some, Option.map_none]))

private theorem counterWord (n : Nat) (fits : n + 1 < 18446744073709551616) :
    wordBinary "AddWithOverflow" 64 n 1 = some (.node "" [.nat (n + 1), .bool false]) := by
  have nFits : n < 18446744073709551616 := by omega
  have notOverflow : ¬ 18446744073709551616 ≤ n + 1 := by omega
  have notOverflow' : ¬ 18446744073709551615 ≤ n := by omega
  simp [wordBinary, nFits, notOverflow, notOverflow', Nat.mod_eq_of_lt fits]

private theorem counterPanic (m : Ops) (a : Args) (s : Store) (n fuel : Nat)
    (counter : s 13 = .nat n) (overflows : 18446744073709551616 ≤ n + 1) :
    run (world m a) code (fuel + 1) 20 s = none := by
  by_cases fits : n < 18446744073709551616
  · have overflow' : 18446744073709551615 ≤ n := by omega
    workerBlock [wordBinary, counter, fits, overflows, overflow']
  · workerBlock [wordBinary, counter, fits]

/-- The entry's setup has nine blocks before the first iterator test at bb9. -/
theorem timedEntry (m : Ops) (a : Args) (graph alpha repeats dots : Val) (k : Nat)
    (resume : ∀ key s, m.start = some key →
      LoopFrame a (initial key) a.subject.toList s →
      (run (world m a) code k 9 s).map observe =
        (loop m a a.subject.toList (initial key)).map expected) :
    (run (world m a) code (k + 9) 0 (enter graph a alpha repeats dots)).map observe =
      (execute m a).map expected := by
  cases started : m.start with
  | none =>
    simp only [execute, started, Option.bind_none, Option.map_none]
    iterate 3 workerBlock [enter, started]
  | some key =>
    simp only [execute, started, Option.bind_some]
    iterate 9 workerBlock [enter, started]
    apply resume key _ started
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp [enter, initial]

theorem timedLoop (m : Ops) (a : Args)
    (word : List Char) (st : State) (s : Store) (k : Nat)
    (frame : LoopFrame a st word s) (enough : loopFuel word ≤ k) :
    (run (world m a) code k 9 s).map observe = (loop m a word st).map expected := by
  induction word generalizing st s k with
  | nil =>
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le enough
    rw [eq, show loopFuel [] + extra = extra + 14 by simp [loopFuel, Nat.add_comm]]
    simp only [loop]
    have iterator := frame.iterator
    iterate 2 workerBlock [iterator]
    refine timedEnd m a st _ ?_ extra
    rcases frame.values with ⟨input, started, subset, seen, generated, count, log⟩
    constructor <;> simp [*]
  | cons c cs ih =>
    have threshold : 16 ≤ k := by
      simp [loopFuel, Nat.mul_succ] at enough
      omega
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le threshold
    have nextFuel : loopFuel cs ≤ extra := by
      simp [eq, loopFuel, Nat.mul_succ] at enough ⊢
      omega
    rw [eq, Nat.add_comm 16 extra]
    rcases frame with ⟨⟨input, started, subset, seen, generated, count, log⟩,
      duration, configRef, ⟨alpha, repeats, dots, config⟩, iterator⟩
    by_cases expired : a.deadline * 1000000 ≤ a.nanos st.reads
    · simp only [loop, expired, ↓reduceIte, Option.pure_def, Option.map_some]
      iterate 5 workerBlock [iterator, expired, duration, count]
      refine timedTimeout m a (poll a st) _ ?_ (extra + 4)
      constructor <;> simp [poll, *]
    · simp only [loop, expired, ↓reduceIte]
      iterate 5 workerBlock [iterator, expired, duration, count]
      by_cases overflow : 18446744073709551616 ≤ st.generated + 1
      · simp only [overflow, ↓reduceIte, Option.map_none]
        rw [counterPanic _ _ _ st.generated (extra + 10) (by simp [*]) overflow, Option.map_none]
      · simp only [overflow, ↓reduceIte]
        have fits := Nat.lt_of_not_ge overflow
        have counterMath := counterWord st.generated fits
        cases moved : m.step st.subset c with
        | none =>
          simp only [moved, Option.bind_eq_bind, Option.bind_none, Option.map_none]
          iterate 3 workerBlock [counterMath, moved]
        | some next =>
          simp only [moved, Option.bind_eq_bind, Option.bind_some]
          by_cases member : next ∈ st.seen
          · simp only [member, not_true_eq_false, false_and, ↓reduceIte]
            iterate 7 workerBlock [counterMath, moved, member]
            refine ih (advanceState (charge (poll a st)) next) _ _ ?_ ?_
            · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
              all_goals simp [advanceState, charge, poll, *]
            · omega
          · by_cases cap : a.cap ≤ st.seen.length
            · simp only [member, not_false_eq_true, true_and, cap, ↓reduceIte,
                Option.pure_def, Option.map_some]
              iterate 7 workerBlock [counterMath, moved, member, cap]
              have sufficient : extra + 4 = (extra - 3) + 7 := by
                unfold loopFuel at nextFuel
                omega
              rw [sufficient]
              refine timedLimit m a (charge (poll a st)) _ ?_ next ?_ (extra - 3)
              · constructor <;> simp [charge, poll, *]
              · simp [*]
            · simp only [member, not_false_eq_true, true_and, cap, ↓reduceIte]
              iterate 11 workerBlock [counterMath, moved, member, cap]
              refine ih (advanceState (charge (poll a st)) next) _ _ ?_ ?_
              · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
                all_goals simp [advanceState, charge, poll, *]
              · exact nextFuel

end RegexRel.OneReader.TimedWorker
