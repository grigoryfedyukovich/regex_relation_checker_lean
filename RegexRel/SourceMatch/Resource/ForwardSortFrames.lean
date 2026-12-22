module

public import Mathlib.Data.Nat.Basic
public import Init.Data.BitVec.Lemmas

/-! Logical bytes of the fixed LLVM allocation objects active during the
borrowed representative's u32 sort. The call graph is followed only inside
the sort. Terminal panic edges and LLVM intrinsics leave this graph. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortFrames

def quickFuel (words : Nat) : Nat := 2 * words.log2

def pivotCopies (words : Nat) : Nat := words.log2 / 3

theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases pos : a = 0
  · simp [pos]
  · apply (Nat.le_log2 (by omega : b ≠ 0)).2
    exact Nat.le_trans (Nat.log2_self_le pos) h

theorem fuel_low_bit {n : Nat} (wide : 2 ≤ n) : quickFuel (n ||| 1) = quickFuel n := by
  have wideOr : 2 ≤ n ||| 1 := Nat.le_trans wide Nat.left_le_or
  have same : (n ||| 1) / 2 = n / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using
      (Nat.shiftRight_or_distrib (a := n) (b := 1) (i := 1))
  unfold quickFuel
  rw [Nat.log2_def (n ||| 1), ite_eq_left wideOr, Nat.log2_def n, ite_eq_left wide, same]

theorem fuel_llvm {n : Nat} (lo : 2 ≤ n) (hi : n < 2^61) :
    ((2 * (63 - ((BitVec.ofNat 64 n ||| 1).clz.setWidth 32))) : BitVec 32).toNat = quickFuel n := by
  let raw := BitVec.ofNat 64 n ||| 1
  have payload : raw.toNat = n ||| 1 := by
    simp only [raw, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    rfl
  have rawNZ : raw ≠ 0 := by
    intro h
    have zero := congrArg BitVec.toNat h
    have enough : n ≤ n ||| 1 := Nat.left_le_or
    rw [payload] at zero
    change n ||| 1 = 0 at zero
    omega
  have rawLog : raw.toNat.log2 < 61 := by
    have log := (Nat.log2_lt (by omega : n ≠ 0)).2 hi
    have same := fuel_low_bit lo
    rw [payload]
    unfold quickFuel at same
    omega
  have count : raw.clz.toNat = 63 - raw.toNat.log2 := by
    rw [BitVec.toNat_clz, ite_eq_right rawNZ]
    omega
  have cast : (raw.clz.setWidth 32).toNat = raw.clz.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have fits : raw.clz.setWidth 32 ≤ (63 : BitVec 32) := by
    change (raw.clz.setWidth 32).toNat ≤ 63
    omega
  change ((2 * (63 - raw.clz.setWidth 32)) : BitVec 32).toNat = quickFuel n
  rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le fits, cast, count]
  change (2 * (63 - (63 - raw.toNat.log2))) % 2^32 = quickFuel n
  rw [Nat.mod_eq_of_lt (by omega), show 63 - (63 - raw.toNat.log2) = raw.toNat.log2 by omega,
    payload]
  exact fuel_low_bit lo

theorem divide_log {n : Nat} (h : 8 ≤ n) : (n / 8).log2 + 3 ≤ n.log2 := by
  have pos : n / 8 ≠ 0 := by omega
  apply (Nat.le_log2 (by omega : n ≠ 0)).2
  rw [Nat.pow_add]
  have bound := Nat.log2_self_le pos
  omega

/-- Consecutive active calls on the quicksort budget. Loop iterations can
consume further budget within a single activation. -/
inductive QuickNest : Nat → Nat → Prop where
  | current (fuel : Nat) : QuickNest fuel 1
  | descend {fuel left copies : Nat} (decreases : left < fuel)
      (child : QuickNest left copies) : QuickNest fuel (1 + copies)

theorem QuickNest.within {fuel copies : Nat} (h : QuickNest fuel copies) :
    copies ≤ 1 + fuel := by
  induction h <;> omega

/-- The pivot helper is first called with one eighth of the current slice.
Each recursive activation happens only once its own sample has eight lanes. -/
inductive PivotNest : Nat → Nat → Prop where
  | current (sample : Nat) : PivotNest sample 1
  | descend {sample copies : Nat} (wide : 8 ≤ sample)
      (child : PivotNest (sample / 8) copies) : PivotNest sample (1 + copies)

theorem PivotNest.within {sample copies : Nat} (h : PivotNest sample copies) :
    copies ≤ 1 + sample.log2 / 3 := by
  induction h with
  | current => omega
  | descend wide child bound =>
    have progress := divide_log wide
    omega

theorem pivot_budget {sample total copies : Nat} (h : PivotNest (sample / 8) copies)
    (call : 64 ≤ sample) (within : sample ≤ total) : copies ≤ pivotCopies total := by
  have progress := Nat.le_trans (divide_log (n := sample) (by omega)) (log_mono within)
  have bound := h.within
  unfold pivotCopies
  omega

structure Frame where
  bytes : Nat
  calls : List String
  deriving Repr

structure Image where
  functions : String → Option Frame
  entry : String
  insertion : String
  large : String
  quick : String
  pivot : String
  unaryPrefix : Nat
  productPrefix : Nat

/-- The constant is the non-recursive call path charge. Extra simultaneous
quicksort and pivot activations multiply their respective LLVM object totals. -/
structure Cost where
  base : Nat
  quick : Nat
  pivot : Nat
  deriving Repr, DecidableEq

def Cost.eval (cost : Cost) (words : Nat) : Nat :=
  cost.base + cost.quick * quickFuel words + cost.pivot * pivotCopies words

def Cost.join (a b : Cost) : Cost :=
  ⟨max a.base b.base, max a.quick b.quick, max a.pivot b.pivot⟩

def Cost.plus (a b : Cost) : Cost :=
  ⟨a.base + b.base, a.quick + b.quick, a.pivot + b.pivot⟩

def noCost : Cost := ⟨0, 0, 0⟩

theorem Cost.mono (cost : Cost) {words ceiling : Nat} (h : words ≤ ceiling) :
    cost.eval words ≤ cost.eval ceiling := by
  have logs := log_mono h
  have fuel : quickFuel words ≤ quickFuel ceiling := Nat.mul_le_mul_left _ logs
  have pivot : pivotCopies words ≤ pivotCopies ceiling := Nat.div_le_div_right logs
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ fuel))
    (Nat.mul_le_mul_left _ pivot)

private theorem Cost.eval_join_right (a b : Cost) (words : Nat) :
    b.eval words ≤ (a.join b).eval words :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_max_right ..)
    (Nat.mul_le_mul_right _ (Nat.le_max_right ..)))
    (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

private theorem Cost.eval_join_left (a b : Cost) (words : Nat) :
    a.eval words ≤ (a.join b).eval words :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_max_left ..)
    (Nat.mul_le_mul_right _ (Nat.le_max_left ..)))
    (Nat.mul_le_mul_right _ (Nat.le_max_left ..))

private theorem Cost.eval_plus (a b : Cost) (words : Nat) :
    (a.plus b).eval words = a.eval words + b.eval words := by
  simp only [Cost.plus, Cost.eval, Nat.add_mul]
  omega

private theorem mapM_member {fn : α → Option β} {xs : List α} {ys : List β}
    (parsed : xs.mapM fn = some ys) {x : α} (present : x ∈ xs) :
    ∃ y ∈ ys, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons first rest ih =>
    simp only [List.mapM_cons] at parsed
    obtain ⟨y, head, check⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨tail, later, result⟩ := Option.bind_eq_some_iff.mp check
    cases Option.some.inj result
    rcases List.mem_cons.mp present with rfl | member
    · exact ⟨y, List.mem_cons_self, head⟩
    · obtain ⟨out, inside, h⟩ := ih later member
      exact ⟨out, List.mem_cons_of_mem _ inside, h⟩

private theorem Cost.eval_max_of_mem {x : Cost} {xs : List Cost} (h : x ∈ xs) (words : Nat) :
    x.eval words ≤ (xs.foldr Cost.join noCost).eval words := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Cost.eval_join_left _ _ _
    · exact Nat.le_trans (ih tail) (Cost.eval_join_right _ _ _)

def Image.localCost (p : Image) (name : String) (f : Frame) : Cost :=
  ⟨f.bytes, if name == p.quick then f.bytes else 0, if name == p.pivot then f.bytes else 0⟩

def Image.withoutSelf (name : String) (f : Frame) : List String :=
  f.calls.filter (· != name)

def Image.cost (p : Image) : Nat → String → Option Cost
  | 0, _ => none
  | fuel + 1, name => do
    let frame ← p.functions name
    let costs ← (withoutSelf name frame).mapM (p.cost fuel)
    return (p.localCost name frame).plus (costs.foldr Cost.join noCost)

def Image.repeatBound (p : Image) (words : Nat) (name : String) : Nat :=
  1 + (if name == p.quick then quickFuel words else 0) +
    (if name == p.pivot then pivotCopies words else 0)

private theorem local_bill (p : Image) (f : Frame) (name : String) {n copies : Nat}
    (within : copies ≤ p.repeatBound n name) :
    copies * f.bytes ≤ (p.localCost name f).eval n := by
  apply Nat.le_trans (Nat.mul_le_mul_right f.bytes within)
  unfold Image.repeatBound Image.localCost Cost.eval
  split <;> split <;> simp_all [Nat.mul_add, Nat.mul_comm]

inductive Activations (p : Image) (words : Nat) (name : String) : Nat → Prop where
  | once : Activations p words name 1
  | quick {copies} (function : name = p.quick) (nest : QuickNest (quickFuel words) copies) :
      Activations p words name copies
  | pivot {sample copies} (function : name = p.pivot) (chosen : 64 ≤ sample)
      (slice : sample ≤ words) (nest : PivotNest (sample / 8) copies) :
      Activations p words name copies

theorem Activations.within {p : Image} {words : Nat} {name : String} {copies : Nat}
    (acts : Activations p words name copies) : copies ≤ p.repeatBound words name := by
  cases acts with
  | once => unfold Image.repeatBound; omega
  | quick named nest =>
    unfold Image.repeatBound
    simp only [named, beq_self_eq_true, ↓reduceIte]
    exact Nat.le_trans nest.within (Nat.le_add_right ..)
  | pivot named chosen slice nest =>
    unfold Image.repeatBound
    simp only [named, beq_self_eq_true, ↓reduceIte]
    have bound := pivot_budget nest chosen slice
    omega

/-- Group consecutive activations of the same function. Other calls use
direct LLVM edges. This describes a simultaneous stack cut. -/
inductive Stack (p : Image) (words : Nat) : String → Nat → Prop where
  | current {name f copies} (found : p.functions name = some f)
      (active : Activations p words name copies) :
      Stack p words name (copies * f.bytes)
  | deeper {name f copies child used} (found : p.functions name = some f)
      (active : Activations p words name copies)
      (edge : child ∈ Image.withoutSelf name f)
      (trace : Stack p words child used) :
      Stack p words name (copies * f.bytes + used)

theorem Image.cost_sound {p : Image} {fuel : Nat} {name : String} {c : Cost}
    (decoded : p.cost fuel name = some c)
    {words used : Nat} (cut : Stack p words name used) : used ≤ c.eval words := by
  induction fuel generalizing name c used with
  | zero => simp [Image.cost] at decoded
  | succ f ih =>
    obtain ⟨frame, found, next⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨costs, parsed, eq⟩ := Option.bind_eq_some_iff.mp next
    cases cut with
    | current lookup within =>
      cases Option.some.inj (lookup.symm.trans found)
      cases Option.some.inj eq
      rw [Cost.eval_plus]
      exact Nat.le_trans (local_bill _ _ _ within.within) (Nat.le_add_right ..)
    | deeper lookup within edge child =>
      cases Option.some.inj (lookup.symm.trans found)
      cases Option.some.inj eq
      rw [Cost.eval_plus]
      refine Nat.add_le_add (local_bill _ _ _ within.within) ?_
      obtain ⟨chosen, present, done⟩ := mapM_member parsed edge
      exact Nat.le_trans (ih done child) (Cost.eval_max_of_mem present _)

end RegexRel.SourceMatch.Resource.ForwardSortFrames
