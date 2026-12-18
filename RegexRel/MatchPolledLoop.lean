module

public import RegexRel.MatchSubjectIdentity
public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.MatchPolledLoop

open RustNfaArena RustNfaMatch
open RustSearchExpand (ObservationSupply)
open RustPublicParsedMatch (sourceWord)

/-- A duplicate-free enumeration of the set's contents. No particular bucket
order, hash function, or allocator behavior is assumed by this representation. -/
def position (cur : Key) (keys : List Key) (count : Nat) : Position :=
  ⟨cur, keys.toFinset, count⟩

def execute (g : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply) :
    List Scalar → Key → List Key → Nat → Option Report
  | [], cur, keys, k =>
    (RustNfaSubset.accepting g cur).map (finish (position cur keys k))
  | c :: rest, cur, keys, k =>
    if clock k ≥ deadline then some (expired (position cur keys k))
    else do
      let next ← MatchClosureStep.move g slots cur c
      if keys.contains next then
        execute g slots cap deadline clock rest next keys (k+1)
      else if keys.length ≥ cap then some (atLimit (position cur keys k) next)
      else execute g slots cap deadline clock rest next (next :: keys) (k+1)

theorem execute_eq (g : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply)
    (word : List Scalar) (cur : Key) (keys : List Key) (k : Nat) (unique : keys.Nodup) :
    execute g slots cap deadline clock word cur keys k =
      loop g slots cap deadline clock word (position cur keys k) := by
  induction word generalizing cur keys k with
  | nil => rfl
  | cons c rest ih =>
    rw [execute, loop]
    by_cases late : deadline ≤ clock k
    · simp [position, late, ge_iff_le]
    simp only [position, ge_iff_le, late, ↓reduceIte, MatchClosureStep.move_eq]
    cases RustNfaStep.step g slots cur c with
    | none => rfl
    | some next =>
      by_cases old : next ∈ keys
      · simp [ih next keys (k+1) unique, advance, position, old]
      · have un : (next :: keys).Nodup := List.nodup_cons.mpr ⟨old, unique⟩
        by_cases full : cap ≤ keys.length <;>
          simp [old, List.toFinset_card_of_nodup unique,
            full, ih next (next :: keys) (k+1) un, advance, position]

def backend (g : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply)
    (s : String) : Option Report := do
  let start ← MatchClosureStep.close g slots [g.start]
  execute g slots cap deadline clock (sourceWord s) start [start] 0

theorem backend_eq (g : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply)
    (s : String) : backend g slots cap deadline clock s =
      run g slots cap deadline clock (sourceWord s) := by
  rw [backend, MatchClosureStep.close_eq, run, RustNfaStep.startSubset]
  cases RustNfaSubset.closureSubset g slots [g.start] with
  | none => rfl
  | some start =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [execute_eq _ _ _ _ _ _ _ _ _ (by simp)]
    simp [initial, position]

end RegexRel.MatchPolledLoop
