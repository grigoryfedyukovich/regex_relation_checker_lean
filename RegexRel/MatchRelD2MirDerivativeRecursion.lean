module

public import RegexRel.MatchRelD2MirDerivativeMemo

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustDerivativeCarrier (Clean pack mkConcat_clean)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD2Steps (Memo MemoKey)

def callKeys : Reg → List Reg
  | .concat (head :: rest) => head :: if nullable head then [Reg.mkConcat rest] else []
  | .alt parts => parts
  | .star inner => [inner]
  | _ => []

/-- The concat tail call uses the normalized suffix rather than an
    arbitrary rebuilt residual. Its size decreases even when packing
    returns the sole remaining child. -/
theorem suffix_smaller (head : Reg) (rest : List Reg) (clean : Clean rest) :
    sizeOf (Reg.mkConcat rest) < sizeOf (Reg.concat (head :: rest)) := by
  rw [mkConcat_clean rest clean]
  cases rest with
  | nil => simp [pack]
  | cons next rest =>
    cases rest with
    | nil => simp [pack]; omega
    | cons another rest => simp [pack]

theorem normal_call_smaller {key child : Reg} (normal : key.Normal) (member : child ∈ callKeys key) :
    child.Normal ∧ sizeOf child < sizeOf key := by
  cases key with
  | null | eps | atom => simp [callKeys] at member
  | star body =>
    have same : child = body := by simpa [callKeys] using member
    subst child
    cases normal with
    | star good _ => exact ⟨good, by simp⟩
  | alt parts =>
    have present : child ∈ parts := member
    have size := List.sizeOf_lt_of_mem present
    cases normal with
    | alt _ _ _ good _ => exact ⟨good child present, by simp; omega⟩
  | concat parts =>
    cases parts with
    | nil => simp [callKeys] at member
    | cons head rest =>
      have clean : Clean (head :: rest) := by
        cases normal with
        | concat _ good item => exact fun key present => ⟨good key present, item key present⟩
      obtain ⟨headClean, tailClean⟩ := RustDerivativeCarrier.clean_cons clean
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨headClean.1, by simp; omega⟩
      · by_cases advance : nullable head
        · have same : child = Reg.mkConcat rest := by simpa [advance] using tail
          subst child
          exact ⟨Reg.mkConcat_normal _ (fun key present => (tailClean key present).1),
            suffix_smaller head rest tailClean⟩
        · simp [advance] at tail

theorem collect_on_keys {Table : Type} (left right : PrivateMemo RustResidualMatch.brzozowski Table)
    (keys : List Reg) (scalar : Scalar) (memo : Table)
    (same : ∀ child ∈ keys, ∀ table, left.resolve table child scalar = right.resolve table child scalar) :
    collect left scalar keys memo = collect right scalar keys memo := by
  induction keys generalizing memo with
  | nil => rfl
  | cons child rest ih =>
    simp only [collect]
    rw [same child List.mem_cons_self, ih _ (fun sub member => same sub (List.mem_cons_of_mem _ member))]

theorem miss_on_keys {Table : Type} (control : Control)
    (left right : PrivateMemo RustResidualMatch.brzozowski Table) (key : Reg) (scalar : Scalar) (memo : Table)
    (same : ∀ child ∈ callKeys key, ∀ table,
      left.resolve table child scalar = right.resolve table child scalar) :
    control.computeMiss left memo key scalar = control.computeMiss right memo key scalar := by
  cases key with
  | null | eps | atom => rfl
  | star inner =>
    simp only [Control.computeMiss]
    rw [same inner (by simp [callKeys])]
  | alt parts =>
    simp only [Control.computeMiss]
    rw [collect_on_keys left right parts scalar memo same]
  | concat parts =>
    cases parts with
    | nil => rfl
    | cons head rest =>
      simp only [Control.computeMiss]
      have first := same head (by simp [callKeys]) memo
      rw [first]
      by_cases nullableHead : nullable head
      · rw [ite_eq_left nullableHead, ite_eq_left nullableHead]
        rw [same (Reg.mkConcat rest) (by simp [callKeys, nullableHead])]
      · simp [nullableHead]

theorem run_on_keys (control : Control) (hash : MemoKey → UInt64)
    (left right : PrivateMemo RustResidualMatch.brzozowski Memo) (key : Reg) (scalar : Scalar) (memo : Memo)
    (same : ∀ child ∈ callKeys key, ∀ table,
      left.resolve table child scalar = right.resolve table child scalar) :
    control.run hash left memo key scalar = control.run hash right memo key scalar := by
  unfold Control.run
  rw [miss_on_keys control left right key scalar memo same]

end RegexRel.MatchRelD2MirDerivative
