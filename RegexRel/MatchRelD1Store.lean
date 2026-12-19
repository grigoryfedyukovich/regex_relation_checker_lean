module

public import RegexRel.RustResidualMatch

@[expose] public section

namespace RegexRel.MatchRelD1Store

open RustResidualMatch

variable {K : Type}

/-- The observable contents of the source ID map are the inverse of the
allocated part of the state vector. The current slot carries the modeled key. -/
structure StoreRep (m : Model K) (ids : K → Option Nat) (s : State K) (k : K) : Prop where
  good : Good m s
  current : keyAt s s.current = some k
  indexed : ∀ key id, ids key = some id ↔ keyAt s id = some key

theorem registered_id_valid {m : Model K} {ids : K → Option Nat} {s : State K} {k key : K}
    {id : Nat} (rep : StoreRep m ids s k) (found : ids key = some id) :
    ∃ h : id < s.states.length, s.states[id] = key :=
  List.getElem?_eq_some_iff.mp ((rep.indexed key id).mp found)

theorem findState_exact [DecidableEq K] {s : State K} (nodup : s.states.Nodup)
    (key : K) (id : Nat) : findState s.states key = some id ↔ keyAt s id = some key := by
  constructor
  · exact findState_hits s.states key id
  · intro stored
    cases h : findState s.states key with
    | none =>
        exact False.elim ((findState_miss s.states key).mp h
          (List.mem_iff_getElem?.mpr ⟨id, stored⟩))
    | some existing =>
        have read := findState_hits s.states key existing h
        have bound := (List.getElem?_eq_some_iff.mp read).1
        exact congrArg some ((nodup.getElem?_inj bound).mp (read.trans stored.symm))

/-- The pointwise interpretation of inserting the start key into an empty ID map. -/
def seedIds [DecidableEq K] (start : K) (key : K) : Option Nat :=
  if key = start then some 0 else none

theorem seed_rep [DecidableEq K] (m : Model K) (start : K) :
    StoreRep m (seedIds start) (seed start) start ∧
      (seed start).states.length = 1 ∧ (seed start).current = 0 ∧ (seed start).cache = [] := by
  refine ⟨⟨start_good m start, rfl, ?_⟩, rfl, rfl, rfl⟩
  intro key id
  cases id with
  | zero =>
      by_cases same : key = start
      · subst key
        simp [seedIds, seed, keyAt]
      · simp [seedIds, same, seed, keyAt, Ne.symm same]
  | succ id => simp [seedIds, seed, keyAt]

/-- Two word histories may produce the same structural key. If both are
registered, their common key determines a single live index. -/
theorem same_key_same_id {m : Model K} {ids : K → Option Nat} {s : State K} {k : K}
    (rep : StoreRep m ids s k) (start : K) (left right : List Scalar) (i j : Nat)
    (leftRead : keyAt s i = some (left.foldl m.step start))
    (rightRead : keyAt s j = some (right.foldl m.step start))
    (equalKey : left.foldl m.step start = right.foldl m.step start) :
    i = j ∧ ids (left.foldl m.step start) = some i := by
  have leftId := (rep.indexed _ _).mpr leftRead
  have rightId := (rep.indexed _ _).mpr rightRead
  rw [equalKey, rightId] at leftId
  exact ⟨(Option.some.inj leftId).symm, (rep.indexed _ _).mpr leftRead⟩

end RegexRel.MatchRelD1Store
