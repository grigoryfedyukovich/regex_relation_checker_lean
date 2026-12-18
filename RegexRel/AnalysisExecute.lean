module

public import RegexRel.AnalysisFirstStop
public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.AnalysisExecute

open RustNfaArena RustNfaMatch
open RustSearchExpand (ObservationSupply)
open AnalysisAttempt (Outcome)
open AnalysisFirstStop (tests Earliest)

def reason : Stop → Outcome
  | .decided _ => .proceed
  | .timeout => .timedOut
  | .stateLimit _ => .atCapacity

/-- Carry the source's generated counter separately from the input cursor.
The capacity check is inside the fresh-key arm and follows the move. -/
def walk (p : AnalysisPoll.Controls) (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply) :
    List Scalar → Position → Nat → Option Report
  | [], pos, gen => (RustNfaSubset.accepting g pos.subset).map fun b =>
      ⟨.decided (AnalysisPoll.finish p b),pos,pos.cursor,gen⟩
  | c :: cs, pos, gen =>
    if AnalysisPoll.late p (clock pos.cursor) d then some ⟨.timeout,pos,pos.cursor+1,gen⟩
    else do
      let cost := AnalysisPoll.charge p gen
      let next ← RustNfaStep.step g slots pos.subset c
      if AnalysisPoll.enter p (decide (next ∈ pos.seen)) && AnalysisPoll.full p pos.seen.card cap then
        some ⟨.stateLimit next,pos,pos.cursor+1,cost⟩
      else
        let registered := AnalysisPoll.register p next pos.subset
        let seen := if AnalysisPoll.enter p (decide (next ∈ pos.seen)) then
          insert registered pos.seen else pos.seen
        walk p g slots cap d clock cs ⟨next,seen,pos.cursor+1⟩ cost

def backend (p : AnalysisPoll.Controls) (g : Nfa) (slots cap d : Nat)
    (clock : ObservationSupply) (word : List Scalar) : Option Report := do
  let start ← RustNfaStep.startSubset g slots
  walk p g slots cap d clock word (initial start) 0

theorem walk_eq (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply)
    (word : List Scalar) (pos : Position) :
    walk AnalysisPoll.original g slots cap d clock word pos pos.cursor =
      loop g slots cap d clock word pos := by
  induction word generalizing pos with
  | nil => rfl
  | cons c cs ih =>
    rw [walk, loop]
    simp only [AnalysisPoll.original, AnalysisPoll.late, AnalysisPoll.charge,
      AnalysisPoll.enter, AnalysisPoll.full, AnalysisPoll.register, ↓reduceIte,
      ge_iff_le, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, expired, atLimit, advance] at ih ⊢
    by_cases late : d ≤ clock pos.cursor
    · simp [late]
    simp only [late, ↓reduceIte]
    cases RustNfaStep.step g slots pos.subset c with
    | none => rfl
    | some next =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      have same : (if next ∉ pos.seen then insert next pos.seen else pos.seen) =
          insert next pos.seen := by
        by_cases old : next ∈ pos.seen
        · simp [old, Finset.insert_eq_of_mem old]
        · simp [old]
      rw [same]
      split
      · rfl
      · exact ih ⟨next,insert next pos.seen,pos.cursor+1⟩

theorem refines (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply) (word : List Scalar) :
    backend AnalysisPoll.original g slots cap d clock word = run g slots cap d clock word := by
  rw [backend, run]
  cases RustNfaStep.startSubset g slots with
  | none => rfl
  | some start => exact walk_eq g slots cap d clock word (initial start)

theorem head_route {g slots cur word keys} (path : Route g slots cur word keys) :
    keys = cur :: keys.tail := by cases path <;> rfl

theorem first_loop {g slots cap d clock word cur keys}
    (path : Route g slots cur word keys) (seen : Finset Key) (k : Nat) (r : Report)
    (ran : loop g slots cap d clock word ⟨cur,seen,k⟩ = some r) :
    AnalysisFirstStop.first cap d k (tests clock k seen keys.tail) =
      (r.position.cursor,reason r.stop) := by
  induction path generalizing seen k r with
  | done current =>
    rw [loop] at ran
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ran
    rfl
  | @next current next scalar tail rest moved later ih =>
    simp only [loop, moved, Option.bind_eq_bind, Option.bind_some] at ran
    have suffix : (current :: rest).tail = next :: rest.tail := head_route later
    rw [suffix,tests,AnalysisFirstStop.first]
    simp only [decide_eq_false_iff_not]
    by_cases late : d ≤ clock k
    · rw [ite_eq_left late] at ran ⊢
      cases ran
      rfl
    rw [ite_eq_right late] at ran ⊢
    by_cases block : next ∉ seen ∧ cap ≤ seen.card
    · rw [ite_eq_left block] at ran ⊢
      cases ran
      rfl
    rw [ite_eq_right block] at ran ⊢
    exact ih _ _ r ran

theorem earliest {g slots cap d clock word start keys r}
    (began : RustNfaStep.startSubset g slots = some start)
    (path : Route g slots start word keys)
    (ran : backend AnalysisPoll.original g slots cap d clock word = some r) :
    Earliest cap d 0 (tests clock 0 {start} keys.tail) r.position.cursor (reason r.stop) := by
  rw [refines, run, began] at ran
  exact (AnalysisFirstStop.first_iff _ _ _ _ _ _).mp (first_loop path {start} 0 r ran)

end RegexRel.AnalysisExecute
