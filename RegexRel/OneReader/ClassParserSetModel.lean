import RegexRel.RustParserClass

/-! Numeric extensionality of normalized interval vectors. Class range
constructors can temporarily include the surrogate interval. The final
alphabet intersection or complement removes it, so equivalence must only
be required on the configured universe before finalization. -/
namespace RegexRel.OneReader.ClassParser
open RustCharsetNormalize (Bounded NumericMember)
open RustIntervals (Normalized WellFormed)
open RustCharsetPrimitives (u32Max alphabetIntervals)
set_option maxHeartbeats 3000000

def AccOK (xs : List Interval) : Prop := Bounded u32Max xs ∧ Normalized xs

theorem boundedLength (xs : List Interval) (h : AccOK xs) :
    xs.length ≤ u32Max+1 := by
  have sorted : (xs.map Interval.lo).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine h.2.2.imp_of_mem ?_
    intro a b ha hb gap
    have wf := h.1 a ha
    omega
  have unique : (xs.map Interval.lo).Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  have subset : xs.map Interval.lo ⊆ List.range (u32Max+1) := by
    intro v member
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by have room := h.1 i hi; omega)
  simpa using unique.length_le_of_subset subset

theorem unionFits (a b : List Interval) (x : AccOK a) (y : AccOK b) :
    a.length+b.length < 2^64 := by
  have l := boundedLength a x
  have r := boundedLength b y
  unfold u32Max at l r
  omega

theorem oneFits (a : List Interval) (x : AccOK a) : a.length < 2^64 := by
  have l := boundedLength a x
  unfold u32Max at l
  omega

theorem emptyAcc : AccOK [] := by simp [AccOK,Bounded,Normalized,WellFormed]

theorem unionAcc (a b : List Interval) (x : AccOK a) (y : AccOK b) :
    AccOK (RustCharsetUnion.union u32Max a b) :=
  let h := RustCharsetUnion.union_contract u32Max a b x.1 y.1 x.2 y.2
  ⟨h.1,h.2.1⟩

theorem singleAcc (c : Char) : AccOK [⟨c.toNat,c.toNat⟩] := by
  have room := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar c)
  exact ⟨by simpa [Bounded,RustDebugChar.ofChar] using room,by simp [Normalized,WellFormed]⟩

theorem rangeAcc (a b : Char) (order : a.toNat ≤ b.toNat) :
    AccOK [⟨a.toNat,b.toNat⟩] := by
  have room := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar b)
  exact ⟨by simpa [Bounded,RustDebugChar.ofChar,order] using room,by simp [Normalized,WellFormed,order]⟩

theorem normalizedTail {i : Interval} {xs : List Interval} (h : Normalized (i::xs)) :
    Normalized xs :=
  ⟨fun j mem => h.1 j (List.mem_cons_of_mem _ mem),(List.pairwise_cons.mp h.2).2⟩

theorem tailGap {i : Interval} {xs : List Interval} (h : Normalized (i::xs))
    {n : Nat} (hit : NumericMember xs n) : i.hi+1 < n := by
  obtain ⟨j,mem,lo,_⟩ := hit
  exact ((List.pairwise_cons.mp h.2).1 j mem).trans_le lo

theorem memberHeadLower {i : Interval} {xs : List Interval} (h : Normalized (i::xs))
    {n : Nat} (hit : NumericMember (i::xs) n) : i.lo ≤ n := by
  obtain ⟨j,mem,lo,_⟩ := hit
  rcases List.mem_cons.mp mem with rfl | tail
  · exact lo
  · have gap := tailGap h (show NumericMember xs n from ⟨_,tail,lo,by assumption⟩)
    have wf := h.1 i (by simp)
    omega

theorem memberHead (i : Interval) (xs : List Interval) (n : Nat) :
    NumericMember (i::xs) n ↔ (i.lo ≤ n ∧ n ≤ i.hi) ∨ NumericMember xs n := by
  simp [NumericMember,List.mem_cons,or_and_right,exists_or]

theorem normalizedNumericUnique (a b : List Interval) (ha : Normalized a) (hb : Normalized b)
    (same : ∀ n, NumericMember a n ↔ NumericMember b n) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons j ys =>
      have hit : NumericMember (j::ys) j.lo := (memberHead j ys j.lo).mpr (.inl ⟨le_rfl,hb.1 j (by simp)⟩)
      have no := (same j.lo).mpr hit
      simp [NumericMember] at no
  | cons i xs ih =>
    cases b with
    | nil =>
      have hit : NumericMember (i::xs) i.lo := (memberHead i xs i.lo).mpr (.inl ⟨le_rfl,ha.1 i (by simp)⟩)
      have no := (same i.lo).mp hit
      simp [NumericMember] at no
    | cons j ys =>
      have wi := ha.1 i (by simp)
      have wj := hb.1 j (by simp)
      have il : NumericMember (i::xs) i.lo := (memberHead i xs i.lo).mpr (.inl ⟨le_rfl,wi⟩)
      have jl : NumericMember (j::ys) j.lo := (memberHead j ys j.lo).mpr (.inl ⟨le_rfl,wj⟩)
      have los : i.lo = j.lo := Nat.le_antisymm (memberHeadLower ha ((same _).mpr jl))
        (memberHeadLower hb ((same _).mp il))
      have his₁ : i.hi ≤ j.hi := by
        by_contra h
        have mem : NumericMember (i::xs) (j.hi+1) := (memberHead i xs _).mpr (.inl ⟨by omega,by omega⟩)
        rcases (memberHead j ys _).mp ((same _).mp mem) with no | tail
        · omega
        · have gap := tailGap hb tail; omega
      have his₂ : j.hi ≤ i.hi := by
        by_contra h
        have mem : NumericMember (j::ys) (i.hi+1) := (memberHead j ys _).mpr (.inl ⟨by omega,by omega⟩)
        rcases (memberHead i xs _).mp ((same _).mpr mem) with no | tail
        · omega
        · have gap := tailGap ha tail; omega
      have heads : i = j := by cases i; cases j; simp_all; omega
      subst j
      congr 1
      apply ih ys (normalizedTail ha) (normalizedTail hb)
      intro n
      constructor
      · intro hit
        have gap := tailGap ha hit
        rcases (memberHead i ys _).mp ((same n).mp ((memberHead i xs n).mpr (.inr hit))) with no | yes
        · omega
        · exact yes
      · intro hit
        have gap := tailGap hb hit
        rcases (memberHead i xs _).mp ((same n).mpr ((memberHead i ys n).mpr (.inr hit))) with no | yes
        · omega
        · exact yes

theorem scalarOfUniverse (mode : Alphabet) (n : Nat) (member : NumericMember (alphabetIntervals mode) n) :
    ∃ c : Scalar, c.val = n := by
  cases mode <;> simp [NumericMember,alphabetIntervals] at member
  · exact ⟨⟨n,by unfold IsScalar; omega⟩,rfl⟩
  · exact ⟨⟨n,by unfold IsScalar; omega⟩,rfl⟩

def finishAcc (mode : Alphabet) (negated : Bool) (a : List Interval) :=
  if negated then RustCharsetAlphabet.complement mode a else RustCharsetAlphabet.clipped mode a

/-- Finalization produces identical concrete interval vectors whenever the
two normalized accumulators have equal membership on valid scalar values. -/
theorem finishAcc_eq (mode : Alphabet) (negated : Bool) (a b : List Interval)
    (ha : AccOK a) (hb : AccOK b)
    (same : ∀ c : Scalar, RustIntervals.test a c = RustIntervals.test b c) :
    finishAcc mode negated a = finishAcc mode negated b := by
  have uni := RustCharsetAlphabet.alphabet_bounded mode
  have unorm := (RustCharsetPrimitives.universe_exact mode).1
  have memberEq (n : Nat) (mem : NumericMember (alphabetIntervals mode) n) :
      NumericMember a n ↔ NumericMember b n := by
    obtain ⟨c,rfl⟩ := scalarOfUniverse mode n mem
    unfold NumericMember
    rw [← RustIntervals.containsRaw_iff _ _ ha.2.wellFormed ha.2.separated,
      ← RustIntervals.containsRaw_iff _ _ hb.2.wellFormed hb.2.separated]
    change RustIntervals.test a c = true ↔ RustIntervals.test b c = true
    rw [same c]
  cases negated
  · obtain ⟨_,an,_,_,_,am⟩ := RustCharsetIntersection.intersection_result u32Max a (alphabetIntervals mode) ha.1 uni ha.2 unorm
    obtain ⟨_,bn,_,_,_,bm⟩ := RustCharsetIntersection.intersection_result u32Max b (alphabetIntervals mode) hb.1 uni hb.2 unorm
    apply normalizedNumericUnique _ _ an bn
    intro n
    rw [am,bm]
    constructor <;> intro h
    · exact ⟨(memberEq n h.2).mp h.1,h.2⟩
    · exact ⟨(memberEq n h.2).mpr h.1,h.2⟩
  · have headroom := RustCharsetAlphabet.alphabet_headroom mode
    obtain ⟨_,an,_,am⟩ := RustCharsetSubtract.subtract_numeric u32Max (alphabetIntervals mode) a headroom ha.1 unorm ha.2
    obtain ⟨_,bn,_,bm⟩ := RustCharsetSubtract.subtract_numeric u32Max (alphabetIntervals mode) b headroom hb.1 unorm hb.2
    apply normalizedNumericUnique _ _ an bn
    intro n
    rw [am,bm]
    constructor <;> intro h
    · exact ⟨h.1,fun h' => h.2 ((memberEq n h.1).mpr h')⟩
    · exact ⟨h.1,fun h' => h.2 ((memberEq n h.1).mp h')⟩

end RegexRel.OneReader.ClassParser
