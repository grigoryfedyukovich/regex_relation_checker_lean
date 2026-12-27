module

public import RegexRel.SourceMatch.Trust.NativeSet14
public import RegexRel.SourceMatch.Trust.MirSubtract14

/-! Binary set calls decode both shared operands, execute the selected MIR
body with live references, and publish its returned words into a separate
native destination. The destination must be disjoint from both operand
allocations and headers. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeBinary14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval Vector project)
open NativeSet14 (Region View)

inductive Op where
  | union | intersect | subtract
  deriving DecidableEq, Repr

def cell (r : Region) (xs : List WordInterval) : Vector :=
  {MirBorrow14.fresh r.owner xs with epoch := r.epoch}

def ref (r : Region) (xs : List WordInterval) : MirBorrow14.Ref :=
  MirBorrow14.handle (cell r xs) .shared

def borrow (r : Region) (xs : List WordInterval) : Vector :=
  MirBorrow14.push (cell r xs) .shared

theorem read_borrow (r : Region) (xs : List WordInterval) :
    MirBorrow14.read (borrow r xs) (ref r xs) = some xs :=
  MirBorrow14.read_new (cell r xs) .shared

def body (op : Op) (l r : Region) (xs ys : List WordInterval) : Option (List WordInterval) :=
  let left := borrow l xs
  let right := borrow r ys
  let lr := ref l xs
  let rr := ref r ys
  match op with
  | .union => (MirUnion14.body left right lr rr).map (·.value)
  | .intersect => (MirIntersect14.body left right lr rr).map (·.value)
  | .subtract => (MirSubtract14.body left right lr rr).map (·.value)

def projected (op : Op) (xs ys : List Interval) : List Interval :=
  match op with
  | .union => RustCharsetUnion.union RustCharsetPrimitives.u32Max xs ys
  | .intersect => RustCharsetIntersection.intersect xs ys
  | .subtract => RustCharsetSubtract.subtract RustCharsetPrimitives.u32Max xs ys

theorem body_exact (op : Op) (l r : Region) (xs ys : List WordInterval)
    (widthL : xs.length < 2^63) (widthR : ys.length < 2^63) :
    ∃ zs, body op l r xs ys = some zs ∧
      zs.map project = projected op (xs.map project) (ys.map project) := by
  have hl := read_borrow l xs
  have hr := read_borrow r ys
  cases op with
  | union =>
    obtain ⟨receipt, ran, _, output⟩ :=
      MirUnion14.body_exact _ _ _ _ xs ys hl hr (by omega)
    exact ⟨receipt.value, by simp [body, ran], output⟩
  | intersect =>
    obtain ⟨receipt, ran, _, output⟩ :=
      MirIntersect14.body_exact _ _ _ _ xs ys hl hr (by omega) (by omega)
    exact ⟨receipt.value, by simp [body, ran], output⟩
  | subtract =>
    obtain ⟨receipt, ran, _, output⟩ := MirSubtract14.body_exact _ _ _ _ xs ys hl hr
    exact ⟨receipt.value, by simp [body, ran], output⟩

/-- Empty allocations do not reserve any bytes. -/
def disjoint (a sizeA b sizeB : Nat) : Prop :=
  sizeA = 0 ∨ sizeB = 0 ∨ a + sizeA ≤ b ∨ b + sizeB ≤ a

instance (a sizeA b sizeB : Nat) : Decidable (disjoint a sizeA b sizeB) := by
  unfold disjoint
  infer_instance

def separate (src : Region) (sp : View) (dst : Region) (dp : View) : Prop :=
  src.owner ≠ dst.owner ∧
  disjoint sp.header 24 dp.header 24 ∧
  disjoint sp.header 24 dst.data (8 * dst.capacity) ∧
  disjoint src.data (8 * src.capacity) dp.header 24 ∧
  disjoint src.data (8 * src.capacity) dst.data (8 * dst.capacity)

instance (src : Region) (sp : View) (dst : Region) (dp : View) :
    Decidable (separate src sp dst dp) := by
  unfold separate
  infer_instance

def run (op : Op) (mem : Heap) (l : Region) (lp : View) (r : Region) (rp : View)
    (dst : Region) (dp : View) : Option Heap :=
  if separate l lp dst dp ∧ separate r rp dst dp then do
    let xs ← NativeSet14.read mem l lp
    let ys ← NativeSet14.read mem r rp
    let zs ← body op l r xs ys
    NativeSet14.publish mem dst dp zs
  else none

theorem refuse_alias {op mem l lp r rp dst dp}
    (invalid : ¬ (separate l lp dst dp ∧ separate r rp dst dp)) :
    run op mem l lp r rp dst dp = none := by
  simp [run, invalid]

theorem refuse_left {op mem l lp r rp dst dp} (missing : NativeSet14.read mem l lp = none) :
    run op mem l lp r rp dst dp = none := by
  simp [run, missing]

theorem refuse_right {op mem l lp r rp dst dp xs}
    (left : NativeSet14.read mem l lp = some xs)
    (missing : NativeSet14.read mem r rp = none) :
    run op mem l lp r rp dst dp = none := by
  simp [run, left, missing]

theorem run_eq {op mem l lp r rp dst dp xs ys zs}
    (sep : separate l lp dst dp ∧ separate r rp dst dp)
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (computed : body op l r xs ys = some zs) :
    run op mem l lp r rp dst dp = NativeSet14.publish mem dst dp zs := by
  simp [run, sep, left, right, computed]

theorem exact {op mem l lp r rp dst dp out xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ran : run op mem l lp r rp dst dp = some out) :
    ∃ zs, body op l r xs ys = some zs ∧ NativeSet14.read out dst dp = some zs := by
  by_cases sep : separate l lp dst dp ∧ separate r rp dst dp
  · obtain ⟨zs, computed, _⟩ := body_exact op l r xs ys (NativeSet14.width left) (NativeSet14.width right)
    rw [run_eq sep left right computed] at ran
    exact ⟨zs, computed, NativeSet14.published ran⟩
  · simp [run, sep] at ran

theorem projected_read {op mem l lp r rp dst dp out xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ran : run op mem l lp r rp dst dp = some out) :
    (NativeSet14.read out dst dp).map (List.map project) =
      some (projected op (xs.map project) (ys.map project)) := by
  obtain ⟨zs, computed, readback⟩ := exact left right ran
  obtain ⟨ws, result, value⟩ := body_exact op l r xs ys (NativeSet14.width left) (NativeSet14.width right)
  rw [computed] at result
  cases result
  simp [readback, value]

/-- Readiness at the exact result length suffices to complete the call. -/
theorem exists_output {op mem l lp r rp dst dp xs ys}
    (sep : separate l lp dst dp ∧ separate r rp dst dp)
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ready : NativeSet14.Ready mem dst dp (projected op (xs.map project) (ys.map project)).length) :
    ∃ out zs, run op mem l lp r rp dst dp = some out ∧
      NativeSet14.read out dst dp = some zs ∧
      zs.map project = projected op (xs.map project) (ys.map project) := by
  obtain ⟨zs, computed, value⟩ := body_exact op l r xs ys (NativeSet14.width left) (NativeSet14.width right)
  have size := congrArg List.length value
  rw [List.length_map] at size
  have space : NativeSet14.Ready mem dst dp zs.length := size.symm ▸ ready
  exact ⟨_, zs, (run_eq sep left right computed).trans (NativeSet14.publish_exact space),
    NativeSet14.read_install space, value⟩

theorem refuse_destination {op mem l lp r rp dst dp xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (bad : ¬ NativeSet14.Ready mem dst dp (projected op (xs.map project) (ys.map project)).length) :
    run op mem l lp r rp dst dp = none := by
  by_cases sep : separate l lp dst dp ∧ separate r rp dst dp
  · obtain ⟨zs, computed, value⟩ := body_exact op l r xs ys (NativeSet14.width left) (NativeSet14.width right)
    have size := congrArg List.length value
    rw [List.length_map] at size
    rw [run_eq sep left right computed]
    exact NativeSet14.refused (size.symm ▸ bad)
  · exact refuse_alias sep

theorem refuse_insufficient_capacity {op mem l lp r rp dst dp xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (short : dst.capacity < (projected op (xs.map project) (ys.map project)).length) :
    run op mem l lp r rp dst dp = none := by
  apply refuse_destination left right
  intro ready
  exact Nat.not_lt_of_ge ready.2.2.2.2.1.1 short

theorem frame {op mem l lp r rp dst dp out xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ran : run op mem l lp r rp dst dp = some out) (q : Nat)
    (outsideHeader : q < dp.header ∨ dp.header + 24 ≤ q)
    (outsideData : q < dst.data ∨ dst.data + 8 * dst.capacity ≤ q) :
    out q = mem q := by
  have sep : separate l lp dst dp ∧ separate r rp dst dp := by
    by_contra bad
    rw [refuse_alias bad] at ran
    contradiction
  obtain ⟨zs, computed, _⟩ := body_exact op l r xs ys (NativeSet14.width left) (NativeSet14.width right)
  rw [run_eq sep left right computed] at ran
  have ready : NativeSet14.Ready mem dst dp zs.length := by
    by_contra bad
    rw [NativeSet14.refused bad] at ran
    contradiction
  have cap : zs.length ≤ dst.capacity := ready.2.2.2.2.1.1
  exact NativeSet14.frame ran q outsideHeader (by omega)

private theorem outside (disj : disjoint a n b k) (lo : a ≤ q) (hi : q < a + n) :
    q < b ∨ b + k ≤ q := by
  unfold disjoint at disj
  omega

theorem preserved {mem out src sp dst dp xs}
    (agree : ∀ q, (q < dp.header ∨ dp.header + 24 ≤ q) →
      (q < dst.data ∨ dst.data + 8 * dst.capacity ≤ q) → out q = mem q)
    (sep : separate src sp dst dp) (read : NativeSet14.read mem src sp = some xs) :
    NativeSet14.read out src sp = some xs := by
  obtain ⟨_, hh, hd, dh, dd⟩ := sep
  obtain ⟨current, header, legal, payload⟩ := NativeSet14.read_spec read
  have headerEq : VecHeader14.read out sp.header = VecHeader14.read mem sp.header := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ _ _ _ (fun q lo hi =>
      agree q (outside hh lo hi) (outside hd lo hi))]
  have cap : xs.length ≤ src.capacity := legal.1
  have dataEq : VecPayload14.read out src.data xs.length = VecPayload14.read mem src.data xs.length := by
    apply VecPayload14.read_congr
    intro q lo hi
    have bound : q < src.data + 8 * src.capacity := by omega
    exact agree q (outside dh lo bound) (outside dd lo bound)
  simp [NativeSet14.read, current, headerEq, header, NativeSet14.descriptor, dataEq, payload]

theorem sources_preserved {op mem l lp r rp dst dp out xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ran : run op mem l lp r rp dst dp = some out) :
    NativeSet14.read out l lp = some xs ∧ NativeSet14.read out r rp = some ys := by
  have sep : separate l lp dst dp ∧ separate r rp dst dp := by
    by_contra bad
    rw [refuse_alias bad] at ran
    contradiction
  exact ⟨preserved (frame left right ran) sep.1 left, preserved (frame left right ran) sep.2 right⟩

def Membership (op : Op) (left right : List Interval) (ch : Scalar) : Prop :=
  match op with
  | .union => RustIntervals.test left ch = true ∨ RustIntervals.test right ch = true
  | .intersect => RustIntervals.test left ch = true ∧ RustIntervals.test right ch = true
  | .subtract => RustIntervals.test left ch = true ∧ RustIntervals.test right ch = false

/-- The subtraction cursor uses saturating successor. Its membership
contract needs one spare endpoint value above the source intervals. -/
def Headroom (op : Op) (left : List Interval) : Prop :=
  op = .subtract → ∀ i ∈ left, i.hi < RustCharsetPrimitives.u32Max

theorem projected_membership {op : Op} {xs ys : List WordInterval}
    (normL : RustIntervals.Normalized (xs.map project))
    (normR : RustIntervals.Normalized (ys.map project))
    (headroom : Headroom op (xs.map project)) :
    RustIntervals.Normalized (projected op (xs.map project) (ys.map project)) ∧
      ∀ ch, RustIntervals.test (projected op (xs.map project) (ys.map project)) ch = true ↔
        Membership op (xs.map project) (ys.map project) ch := by
  have fitL := MirNormalizeLookup14.bounded xs
    (fun i mem => normL.wellFormed (project i) (List.mem_map.mpr ⟨i, mem, rfl⟩))
  have fitR := MirNormalizeLookup14.bounded ys
    (fun i mem => normR.wellFormed (project i) (List.mem_map.mpr ⟨i, mem, rfl⟩))
  cases op with
  | union =>
    obtain ⟨_, norm, member, _, _, _⟩ :=
      RustCharsetUnion.union_contract _ _ _ fitL fitR normL normR
    exact ⟨norm, member⟩
  | intersect =>
    obtain ⟨_, norm, _, member⟩ :=
      RustCharsetIntersection.intersect_contract _ _ _ fitL fitR normL normR
    exact ⟨norm, member⟩
  | subtract =>
    obtain ⟨norm, _, member⟩ :=
      RustCharsetSubtract.subtract_contract _ _ _ (headroom rfl) fitR normL normR
    exact ⟨norm, member⟩

theorem membership {op mem l lp r rp dst dp out xs ys}
    (left : NativeSet14.read mem l lp = some xs)
    (right : NativeSet14.read mem r rp = some ys)
    (ran : run op mem l lp r rp dst dp = some out)
    (normL : RustIntervals.Normalized (xs.map project))
    (normR : RustIntervals.Normalized (ys.map project))
    (headroom : Headroom op (xs.map project)) :
    ∃ zs, NativeSet14.read out dst dp = some zs ∧ RustIntervals.Normalized (zs.map project) ∧
      ∀ ch, RustIntervals.test (zs.map project) ch = true ↔
        Membership op (xs.map project) (ys.map project) ch := by
  obtain ⟨zs, _, got⟩ := exact left right ran
  have output := projected_read left right ran
  rw [got, Option.map_some, Option.some.injEq] at output
  exact ⟨zs, got, output.symm ▸ projected_membership normL normR headroom⟩

end RegexRel.SourceMatch.Trust.NativeBinary14
