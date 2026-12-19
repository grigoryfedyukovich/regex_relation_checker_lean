module

public import RegexRel.MatchRelD2MemoWalk

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open RustResidualFrontier (derive deriveWith nullable)
open MatchRelD2Steps (Memo MemoKey compute)
open MatchRelD2MemoWalk (PrivateMemo)

structure Control where
  useLookupHit : Bool
  atomAcceptsWhen : Bool
  deriving DecidableEq

def pinnedControl : Control := ⟨true, true⟩

/-- This ordered iterator models the alternative mapper's recursive calls.
    A later member receives the memo returned by the preceding member. -/
def collect {Table : Type} (calls : PrivateMemo RustResidualMatch.brzozowski Table)
    (scalar : Scalar) : List Reg → Table → List Reg × Table
  | [], memo => ([], memo)
  | head :: rest, memo =>
    let first := calls.resolve memo head scalar
    let later := collect calls scalar rest first.2
    (first.1 :: later.1, later.2)

def Control.computeMiss {Table : Type} (control : Control)
    (calls : PrivateMemo RustResidualMatch.brzozowski Table) (memo : Table)
    (key : Reg) (scalar : Scalar) : Reg × Table :=
  match key with
  | .null | .eps => (.null, memo)
  | .atom ranges => (if Reg.label ranges scalar = control.atomAcceptsWhen then .eps else .null, memo)
  | .concat [] => (.null, memo)
  | .concat (head :: rest) =>
    let tail := Reg.mkConcat rest
    let first := calls.resolve memo head scalar
    let branch := Reg.mkConcat [first.1, tail]
    if nullable head then
      let other := calls.resolve first.2 tail scalar
      (Reg.mkAlt [branch, other.1], other.2)
    else (branch, first.2)
  | .alt branches =>
    let values := collect calls scalar branches memo
    (Reg.mkAlt values.1, values.2)
  | .star inner =>
    let first := calls.resolve memo inner scalar
    (Reg.mkConcat [first.1, key], first.2)

/-- A successful probe clones the cached value. Otherwise the current
    frame computes a value and inserts it into the updated recursive memo.
    Key and result clones are interpreted by structural value identity. -/
def Control.run (control : Control) (hash : MemoKey → UInt64)
    (calls : PrivateMemo RustResidualMatch.brzozowski Memo) (memo : Memo)
    (key : Reg) (scalar : Scalar) : Reg × Memo :=
  let lookupKey : MemoKey := (key, scalar)
  let found := RustResidualCache.lookup hash lookupKey memo
  let computeNew := fun _ : Unit =>
    let result := control.computeMiss calls memo key scalar
    (result.1, ⟨hash lookupKey, lookupKey, result.1⟩ :: result.2)
  match found with
  | some value => if control.useLookupHit then (value, memo) else computeNew ()
  | none => computeNew ()

theorem collect_exact {Table : Type} (calls : PrivateMemo RustResidualMatch.brzozowski Table)
    (scalar : Scalar) (keys : List Reg) (memo : Table) (valid : calls.Valid memo) :
    (collect calls scalar keys memo).1 = keys.map (derive scalar) ∧
      calls.Valid (collect calls scalar keys memo).2 := by
  induction keys generalizing memo with
  | nil => exact ⟨rfl, valid⟩
  | cons head rest ih =>
    have first := calls.exact memo head scalar valid
    have later := ih _ first.2
    exact ⟨congrArg₂ List.cons first.1 later.1, later.2⟩

theorem miss_exact {Table : Type} (calls : PrivateMemo RustResidualMatch.brzozowski Table)
    (memo : Table) (key : Reg) (scalar : Scalar) (normal : key.Normal)
    (valid : calls.Valid memo) :
    (pinnedControl.computeMiss calls memo key scalar).1 = derive scalar key ∧
      calls.Valid (pinnedControl.computeMiss calls memo key scalar).2 := by
  cases key with
  | null => exact ⟨by simp [Control.computeMiss, derive, deriveWith], valid⟩
  | eps => exact ⟨by simp [Control.computeMiss, derive, deriveWith], valid⟩
  | atom ranges =>
    cases hit : Reg.label ranges scalar <;>
      exact ⟨by simp [Control.computeMiss, pinnedControl, derive, deriveWith, hit], valid⟩
  | concat parts =>
    cases parts with
    | nil => exact ⟨by simp [Control.computeMiss, derive, deriveWith, RustResidualFrontier.concatDerivative], valid⟩
    | cons head rest =>
      have first := calls.exact memo head scalar valid
      have step := MatchRelD2Steps.normalized_concat_step scalar head rest normal
      by_cases empty : nullable head
      · have later := calls.exact (calls.resolve memo head scalar).2 (Reg.mkConcat rest) scalar first.2
        have headEq : (calls.resolve memo head scalar).1 = derive scalar head := first.1
        have tailEq : (calls.resolve (calls.resolve memo head scalar).2 (Reg.mkConcat rest) scalar).1 =
            derive scalar (Reg.mkConcat rest) := later.1
        exact ⟨by simp [Control.computeMiss, step, empty, headEq, tailEq],
          by simpa [Control.computeMiss, empty] using later.2⟩
      · exact ⟨by simp [Control.computeMiss, step, empty, show
          (calls.resolve memo head scalar).1 = derive scalar head from first.1],
          by simpa [Control.computeMiss, empty] using first.2⟩
  | alt branches =>
    have results := collect_exact calls scalar branches memo valid
    have values := congrArg Reg.mkAlt results.1
    unfold derive at values
    exact ⟨by simpa only [Control.computeMiss, derive, deriveWith] using values, results.2⟩
  | star inner =>
    have innerResult := calls.exact memo inner scalar valid
    exact ⟨by simp [Control.computeMiss, derive, deriveWith, show
      (calls.resolve memo inner scalar).1 = derive scalar inner from innerResult.1],
      innerResult.2⟩

theorem pinned_memo_exact (hash : MemoKey → UInt64)
    (calls : PrivateMemo RustResidualMatch.brzozowski Memo)
    (cacheMeaning : ∀ memo, calls.Valid memo ↔ RustResidualCache.Valid hash compute memo)
    (memo : Memo) (key : Reg) (scalar : Scalar) (normal : key.Normal) (valid : calls.Valid memo) :
    let result := pinnedControl.run hash calls memo key scalar
    result.1 = derive scalar key ∧ RustResidualCache.Valid hash compute result.2 := by
  let cacheKey : MemoKey := (key, scalar)
  cases hit : RustResidualCache.lookup hash cacheKey memo with
  | some found =>
    have sound := RustResidualCache.lookup_sound hash compute cacheKey memo ((cacheMeaning memo).mp valid) found hit
    change found = derive scalar key at sound
    simpa [Control.run, pinnedControl, show (key, scalar) = cacheKey from rfl, hit]
      using And.intro sound ((cacheMeaning memo).mp valid)
  | none =>
    have outcome := miss_exact calls memo key scalar normal valid
    refine ⟨by simpa [Control.run, cacheKey, hit] using outcome.1, ?_⟩
    simp only [Control.run, show (key, scalar) = cacheKey from rfl, hit]
    intro row member
    rcases List.mem_cons.mp member with rfl | prior
    · exact ⟨rfl, outcome.1⟩
    · exact ((cacheMeaning _).mp outcome.2) row prior

theorem pinned_memo_hit (hash : MemoKey → UInt64)
    (calls : PrivateMemo RustResidualMatch.brzozowski Memo) (memo : Memo)
    (key : Reg) (scalar : Scalar) (found : Reg)
    (hit : RustResidualCache.lookup hash (key, scalar) memo = some found) :
    pinnedControl.run hash calls memo key scalar = (found, memo) := by
  simp [Control.run, pinnedControl, hit]

end RegexRel.MatchRelD2MirDerivative
