module

public import RegexRel.MatchRelA1MirRefine

@[expose] public section

/-!
# The partition-point call in the interval lookup

The library contract says what every valid element reports on each side of
the returned index. The implementation below witnesses satisfiability with a
terminating size-halving search on 64-bit indices. It records the probes of
this witness only. The contract does not require a particular library trace.
-/

namespace RegexRel.SourceMatch.Partition

open RustAstAdapter MatchRelA1MirCaptured MatchRelA1MirRefine MatchRelA1Execute

/-- The closure captures one scalar and reads the start of its argument. -/
def predicate (ch : Scalar) (edge : Interval) : Bool :=
  MatchRelA1Execute.Closure.test captured.typedClosure ch.val edge

theorem predicate_eq (ch : Scalar) (edge : Interval) :
    predicate ch edge = decide (edge.lo ≤ ch.val) := rfl

/-- A partition slot may be the one-past-end position. Only valid indices
are supplied to the predicate. -/
structure Spec (xs : CheckedSet) (ch : Scalar) (k : Nat) : Prop where
  bound : k ≤ xs.val.length
  partition : ∀ (i : Nat) (h : i < xs.val.length),
    predicate ch xs.val[i] = decide (i < k)

theorem cut_spec (xs : CheckedSet) (ch : Scalar) :
    Spec xs ch (captured.cut xs.val ch) := by
  refine ⟨RustIntervals.partitionPoint_le xs.val ch.val, ?_⟩
  intro i hi
  have eq := captured_predicate_partitioned xs ch i hi
  rw [RustBinarySearchOrder.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at eq
  exact eq

theorem Spec.unique {xs : CheckedSet} {ch : Scalar} {k l : Nat}
    (hk : Spec xs ch k) (hl : Spec xs ch l) : k = l := by
  have same : ∀ i < xs.val.length, (i < k ↔ i < l) := by
    intro i hi
    exact decide_eq_decide.mp ((hk.partition i hi).symm.trans (hl.partition i hi))
  have h₁ := hk.bound
  have h₂ := hl.bound
  rcases Nat.lt_trichotomy k l with h | h | h
  · have := same k (by omega)
    omega
  · exact h
  · have := same l (by omega)
    omega

theorem spec_iff (xs : CheckedSet) (ch : Scalar) (k : Nat) :
    Spec xs ch k ↔ k = captured.cut xs.val ch :=
  ⟨fun h => h.unique (cut_spec xs ch), fun h => h.symm ▸ cut_spec xs ch⟩

theorem exists_unique (xs : CheckedSet) (ch : Scalar) :
    ∃! k, Spec xs ch k :=
  ⟨_, cut_spec xs ch, fun _ h => h.unique (cut_spec xs ch)⟩


/-- A failed read stays observable. Reads outside the represented slice need
no specification. -/
abbrev Probe := UInt64 → Option Bool

structure Read where
  index : UInt64
  bit : Bool
  deriving DecidableEq, Repr

structure Run where
  slot : UInt64
  reads : List Read
  deriving DecidableEq, Repr

def Run.prepend (i : UInt64) (bit : Bool) (r : Run) : Run :=
  { r with reads := ⟨i,bit⟩ :: r.reads }

def half (size : UInt64) := size / 2
def remaining (size : UInt64) := size - half size
def midpoint (base size : UInt64) := base + half size

theorem half_exact (size : UInt64) : (half size).toNat = size.toNat / 2 := by
  simp [half]

theorem half_safe (size : UInt64) : half size ≤ size := by
  rw [UInt64.le_iff_toNat_le, half_exact]
  omega

theorem remaining_exact (size : UInt64) :
    (remaining size).toNat = size.toNat - size.toNat / 2 := by
  rw [remaining, UInt64.toNat_sub_of_le _ _ (half_safe size), half_exact]

theorem midpoint_exact (base size : UInt64)
    (room : base.toNat + size.toNat < 2^64) :
    (midpoint base size).toNat = base.toNat + size.toNat / 2 := by
  rw [midpoint, UInt64.toNat_add, half_exact]
  exact Nat.mod_eq_of_lt (by omega)

theorem shrink (size : UInt64) (step : 1 < size) :
    (remaining size).toNat < size.toNat := by
  rw [remaining_exact]
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_one] at step
  omega

/-- Run on a nonempty window. The final comparison also calls the closure,
even when its argument is the previous midpoint. -/
def loop (probe : Probe) (base size : UInt64) : Option Run :=
  if _h : 1 < size then
    let mid := midpoint base size
    match probe mid with
    | none => none
    | some bit =>
      (loop probe (if bit then mid else base) (remaining size)).map (Run.prepend mid bit)
  else
    match probe base with
    | none => none
    | some bit => some ⟨if bit then base + 1 else base, [⟨base,bit⟩]⟩
termination_by size.toNat
decreasing_by exact shrink size _h

def machine (probe : Probe) (len : UInt64) : Option Run :=
  if len = 0 then some ⟨0, []⟩ else loop probe 0 len

/-- On an in-bounds probe, report whether its index precedes the partition. -/
def ReadsCut (probe : Probe) (n k : Nat) : Prop :=
  ∀ i : UInt64, i.toNat < n → probe i = some (decide (i.toNat < k))

/-- Every observed bit came from the supplied probe at the recorded, valid index. -/
def ValidRead (probe : Probe) (n k : Nat) (r : Read) : Prop :=
  r.index.toNat < n ∧ probe r.index = some r.bit ∧ r.bit = decide (r.index.toNat < k)

theorem ReadsCut.read {probe : Probe} {n k : Nat}
    (h : ReadsCut probe n k) (i : UInt64) (valid : i.toNat < n) :
    ValidRead probe n k ⟨i, decide (i.toNat < k)⟩ :=
  ⟨valid, h i valid, rfl⟩

/-- A nonempty search window encloses the slot. The left edge can be an
element strictly before the slot, or the original zero base. -/
theorem loop_correct {probe : Probe} {n k : Nat}
    (reads : ReadsCut probe n k) (room : n < 2^64) (base size : UInt64)
    (pos : 0 < size.toNat) (fit : base.toNat + size.toNat ≤ n)
    (left : base.toNat = 0 ∨ base.toNat < k)
    (right : k ≤ base.toNat + size.toNat) :
    ∃ r, loop probe base size = some r ∧ r.slot.toNat = k ∧
      (∀ e ∈ r.reads, ValidRead probe n k e) ∧
      r.reads.length = RustBinarySearch.rounds size.toNat + 1 := by
  by_cases step : 1 < size
  · have many : 1 < size.toNat := by simpa only [UInt64.lt_iff_toNat_lt, UInt64.toNat_one] using step
    let mid := midpoint base size
    have exactMid : mid.toNat = base.toNat + size.toNat / 2 :=
      midpoint_exact base size (Nat.lt_of_le_of_lt fit room)
    have valid : mid.toNat < n := by omega
    let bit := decide (mid.toNat < k)
    let next := if bit then mid else base
    have eq := remaining_exact size
    have windows : next.toNat + (remaining size).toNat ≤ n ∧
        (next.toNat = 0 ∨ next.toNat < k) ∧ k ≤ next.toNat + (remaining size).toNat := by
      simp only [next, bit, decide_eq_true_eq]
      split <;> omega
    obtain ⟨r, hr, hk, hv, hc⟩ :=
      loop_correct reads room next (remaining size) (by omega) windows.1 windows.2.1 windows.2.2
    refine ⟨Run.prepend mid bit r, ?_, hk, ?_, ?_⟩
    · rw [loop]
      simp only [step, ↓reduceDIte, reads (midpoint base size) valid]
      change (loop probe next (remaining size)).map (Run.prepend mid bit) = _
      rw [hr]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact reads.read mid valid
      · exact hv e hm
    · simp only [Run.prepend, List.length_cons, hc, RustBinarySearch.rounds_step _ many, eq]
      omega
  · have one : size.toNat = 1 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_one] at step
      omega
    have valid : base.toNat < n := by omega
    let bit := decide (base.toNat < k)
    refine ⟨⟨if bit then base + 1 else base, [⟨base,bit⟩]⟩, ?_, ?_, ?_, ?_⟩
    · rw [loop]
      simp only [step, ↓reduceDIte, reads _ valid, bit]
    · have inc : (base + 1).toNat = base.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [bit, decide_eq_true_eq]
      split <;> omega
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      exact reads.read base valid
    · rw [RustBinarySearch.rounds_stop _ (by omega)]
      rfl
termination_by size.toNat
decreasing_by exact shrink size step

/-- No callback failure, arithmetic wrap, or invalid read is needed to
implement this contract. The search can include empty and full prefixes. -/
theorem machine_correct {probe : Probe} {n k : Nat}
    (reads : ReadsCut probe n k) (room : n < 2^64) (bound : k ≤ n) :
    ∃ r, machine probe n.toUInt64 = some r ∧ r.slot.toNat = k ∧
      (∀ e ∈ r.reads, ValidRead probe n k e) ∧
      r.reads.length = RustBinarySearch.comparisonCount n := by
  by_cases zero : n = 0
  · subst n
    exact ⟨⟨0,[]⟩, rfl, (Nat.eq_zero_of_le_zero bound).symm, by simp, rfl⟩
  · have width : n.toUInt64.toNat = n := Nat.mod_eq_of_lt room
    have hn : n.toUInt64 ≠ 0 := by
      intro e
      rw [e, UInt64.toNat_zero] at width
      exact zero width.symm
    obtain ⟨r, hr, hk, hv, hc⟩ :=
      loop_correct reads room 0 n.toUInt64 (by omega) (by simp [width]) (Or.inl rfl) (by simpa [width])
    refine ⟨r, ?_, hk, hv, ?_⟩
    · exact (ite_eq_right hn : machine probe n.toUInt64 = _).trans hr
    · simpa only [width, RustBinarySearch.comparisonCount, zero, ↓reduceIte] using hc

/-- Closure invocation after an indexed read of the represented interval. -/
def probeAt (xs : List Interval) (ch : Scalar) : Probe :=
  fun i => xs[i.toNat]?.map (predicate ch)

theorem probeAt_reads (xs : CheckedSet) (ch : Scalar) :
    ReadsCut (probeAt xs.val ch) xs.val.length (captured.cut xs.val ch) := by
  intro i hi
  rw [probeAt, List.getElem?_eq_getElem hi, Option.map_some, (cut_spec xs ch).partition]

def run (xs : List Interval) (ch : Scalar) : Option Run :=
  machine (probeAt xs ch) xs.length.toUInt64

/-- Project the answer for use by the pure model. The certified run returns
some result, so the fallback cannot affect any such call. -/
def search (xs : List Interval) (ch : Scalar) : Nat :=
  ((run xs ch).map (fun r => r.slot.toNat)).getD 0

theorem run_spec (xs : CheckedSet) (ch : Scalar) (room : xs.val.length < 2^64) :
    ∃ r, run xs.val ch = some r ∧ Spec xs ch r.slot.toNat ∧
      (∀ e ∈ r.reads, ValidRead (probeAt xs.val ch) xs.val.length r.slot.toNat e) ∧
      r.reads.length = RustBinarySearch.comparisonCount xs.val.length := by
  obtain ⟨r, hr, hk, hv, hc⟩ :=
    machine_correct (probeAt_reads xs ch) room (cut_spec xs ch).bound
  exact ⟨r, hr, (spec_iff xs ch _).mpr hk, hk.symm ▸ hv, hc⟩

theorem search_spec (xs : CheckedSet) (ch : Scalar) (room : xs.val.length < 2^64) :
    Spec xs ch (search xs.val ch) := by
  obtain ⟨r, hr, hs, _⟩ := run_spec xs ch room
  rw [search, hr]
  exact hs

/-- Exact logarithmic criterion for the number of rounds before the final
comparison, including the empty window. -/
theorem rounds_le_iff (n d : Nat) : RustBinarySearch.rounds n ≤ d ↔ n ≤ 2^d := by
  induction d generalizing n with
  | zero =>
    by_cases h : 1 < n
    · rw [RustBinarySearch.rounds_step _ h, Nat.pow_zero]
      omega
    · rw [RustBinarySearch.rounds_stop _ (by omega), Nat.pow_zero]
      omega
  | succ d ih =>
    by_cases h : 1 < n
    · rw [RustBinarySearch.rounds_step _ h, Nat.pow_succ]
      have := ih (n - n / 2)
      omega
    · have p : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      rw [RustBinarySearch.rounds_stop _ (by omega)]
      omega

theorem comparison_budget (n d : Nat) :
    RustBinarySearch.comparisonCount n ≤ d + 1 ↔ n ≤ 2^d := by
  by_cases zero : n = 0
  · simp [RustBinarySearch.comparisonCount, zero]
  · simp only [RustBinarySearch.comparisonCount, zero, ↓reduceIte, Nat.add_le_add_iff_right,
      rounds_le_iff]

theorem max_probes {probe : Probe} {n k : Nat} (reads : ReadsCut probe n k)
    (room : n < 2^64) (bound : k ≤ n) {r : Run} (ok : machine probe n.toUInt64 = some r) :
    r.reads.length ≤ 65 := by
  obtain ⟨s, hs, _, _, hc⟩ := machine_correct reads room bound
  obtain rfl := Option.some.inj (ok.symm.trans hs)
  rw [hc]
  exact (comparison_budget n 64).mpr (Nat.le_of_lt room)

/-- On a 64-bit target the signed maximum allocation size allows strictly
fewer than 2^60 eight-byte intervals. -/
theorem interval_budget {probe : Probe} {n k : Nat} (reads : ReadsCut probe n k)
    (bytes : 8 * n < 2^63) (bound : k ≤ n) {r : Run} (ok : machine probe n.toUInt64 = some r) :
    r.reads.length ≤ 61 := by
  obtain ⟨s, hs, _, _, hc⟩ := machine_correct reads (by omega) bound
  obtain rfl := Option.some.inj (ok.symm.trans hs)
  rw [hc]
  exact (comparison_budget n 60).mpr (by omega)

/-- On the empty slice the callback is never evaluated. On a singleton,
changing only the bit can change the returned slot. A missing bit is a fault. -/
theorem empty_run (probe : Probe) : machine probe 0 = some ⟨0, []⟩ := rfl

theorem singleton_run (probe : Probe) :
    machine probe 1 = (probe 0).map (fun bit =>
      ⟨if bit then 1 else 0, [⟨0,bit⟩]⟩) := by
  rw [machine, ite_eq_right (by decide), loop]
  cases probe 0 <;> simp

/-- The witness evaluates both the midpoint and the final candidate. A
repeated probe is observable when the last interval is the predecessor. -/
theorem two_intervals (ch : Scalar) (a b : Interval)
    (pass : b.lo ≤ ch.val) :
    run [a,b] ch = some ⟨2,[⟨1,true⟩,⟨1,true⟩]⟩ := by
  change machine (probeAt [a,b] ch) 2 = _
  have hb : probeAt [a,b] ch 1 = some true := by
    change some (decide (b.lo ≤ ch.val)) = _
    simp [pass]
  rw [machine, ite_eq_right (by decide), loop, dite_eq_left (by decide)]
  simp only [show midpoint 0 2 = 1 by decide, hb, ↓reduceIte,
    show remaining 2 = 1 by decide]
  rw [loop, dite_eq_right (by decide), hb]
  rfl

/-- Equality of a start and the captured scalar must pass the closure. A
strict-comparison replacement gives the wrong partition certificate. -/
theorem changed_comparison (ch : Scalar) :
    let xs : CheckedSet := ⟨[⟨ch.val,ch.val⟩], by
      simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
    run xs.val ch = some ⟨1,[⟨0,true⟩]⟩ ∧
    machine (fun _ => some (decide (ch.val < ch.val))) 1 = some ⟨0,[⟨0,false⟩]⟩ ∧
    ¬ Spec xs ch 0 ∧ machine (fun _ => none) 1 = none := by
  intro xs
  have hit : probeAt xs.val ch 0 = some true := by
    change some (decide (ch.val ≤ ch.val)) = _
    simp
  change machine (probeAt xs.val ch) 1 = _ ∧ _
  rw [singleton_run, hit, singleton_run, singleton_run]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp
  · intro bad
    have impossible := bad.partition 0 (show 0 < 1 by decide)
    change decide (ch.val ≤ ch.val) = false at impossible
    simp at impossible

end RegexRel.SourceMatch.Partition
