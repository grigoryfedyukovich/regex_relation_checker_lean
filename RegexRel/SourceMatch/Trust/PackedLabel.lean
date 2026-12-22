module

public import RegexRel.SourceMatch.Artifact
public import RegexRel.SourceMatch.Execution
public import RegexRel.SourceMatch.Partition
public import RegexRel.SourceMatch.Renderer

/-! Indexed interval lookup. The search makes the same midpoint and final
predicate calls as the represented size-halving implementation. The caller
trace records the original Rust MIR branches and predecessor read. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedLabel

open MatchRelA1MirCaptured (captured)
open MatchRelA1MirDecode (Lookup)
open RustAstAdapter (CheckedSet)

abbrev Probe := Nat → Option Bool

structure Read where
  index : Nat
  bit : Bool
  deriving DecidableEq, Repr

structure Search where
  cut : Nat
  reads : List Read
  deriving DecidableEq, Repr

def loop (probe : Probe) (base size : Nat) : Option Search :=
  if h : 1 < size then
    let mid := base + size / 2
    (probe mid).bind fun bit =>
      (loop probe (if bit then mid else base) (size - size / 2)).map fun r =>
        {r with reads := ⟨mid,bit⟩ :: r.reads}
  else
    (probe base).map fun bit => ⟨if bit then base + 1 else base, [⟨base,bit⟩]⟩
termination_by size
decreasing_by exact RustBinarySearch.remaining_lt h

def search (probe : Probe) (size : Nat) : Option Search :=
  if size = 0 then some ⟨0,[]⟩ else loop probe 0 size

def ValidRead (probe : Probe) (size : Nat) (e : Read) : Prop :=
  e.index < size ∧ probe e.index = some e.bit

/-- The current nonempty window encloses the partition. The base is either
the original zero or a verified true position. A false midpoint bounds
the cut from above without changing that base. -/
theorem loop_correct (probe : Probe) (n cut base size : Nat)
    (reads : ∀ i < n, probe i = some (decide (i < cut)))
    (positive : 0 < size) (fits : base + size ≤ n)
    (lower : base = 0 ∨ base < cut) (upper : cut ≤ base + size) :
    ∃ r, loop probe base size = some r ∧ r.cut = cut ∧
      (∀ e ∈ r.reads, ValidRead probe n e) ∧
      r.reads.length = RustBinarySearch.rounds size + 1 := by
  by_cases step : 1 < size
  · let mid := base + size / 2
    let bit := decide (mid < cut)
    let next := if bit then mid else base
    have valid : mid < n := by dsimp [mid]; omega
    have window : next + (size - size / 2) ≤ n ∧
        (next = 0 ∨ next < cut) ∧ cut ≤ next + (size - size / 2) := by
      dsimp [next, bit, mid]
      simp only [decide_eq_true_eq]
      split <;> omega
    obtain ⟨r, ran, index, trace, count⟩ :=
      loop_correct probe n cut next (size - size / 2) reads (by omega)
        window.1 window.2.1 window.2.2
    refine ⟨{r with reads := ⟨mid,bit⟩ :: r.reads}, ?_, index, ?_, ?_⟩
    · rw [loop, dite_eq_left step]
      change (probe mid).bind _ = _
      rw [reads mid valid, Option.bind_some]
      change (loop probe next (size - size / 2)).map _ = _
      rw [ran]
      rfl
    · intro e member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨valid, reads _ valid⟩
      · exact trace e later
    · simp only [List.length_cons, count, RustBinarySearch.rounds_step _ step, Nat.add_comm]
  · have valid : base < n := by omega
    let bit := decide (base < cut)
    refine ⟨⟨if bit then base + 1 else base, [⟨base,bit⟩]⟩, ?_, ?_, ?_, ?_⟩
    · rw [loop, dite_eq_right step, reads base valid]
      rfl
    · simp only [bit, decide_eq_true_eq]
      split <;> omega
    · intro e member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨valid, reads _ valid⟩
    · rw [RustBinarySearch.rounds_stop _ (by omega)]
      rfl
termination_by size
decreasing_by exact RustBinarySearch.remaining_lt step

def Search.ofWord (r : Partition.Run) : Search :=
  ⟨r.slot.toNat, r.reads.map fun e => ⟨e.index.toNat,e.bit⟩⟩

/-- The indexed search and the word machine produce the same probe
sequence, including failed reads and the repeated final comparison. -/
theorem loop_word (read : Probe) (base size : UInt64) (positive : 0 < size.toNat)
    (room : base.toNat + size.toNat < 2^64) :
    loop read base.toNat size.toNat =
      (Partition.loop (fun i => read i.toNat) base size).map Search.ofWord := by
  have stepWord : 1 < size ↔ 1 < size.toNat := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_one]
  by_cases step : 1 < size.toNat
  · have step' := stepWord.mpr step
    let mid := Partition.midpoint base size
    let remaining := Partition.remaining size
    have midEq : mid.toNat = base.toNat + size.toNat / 2 := Partition.midpoint_exact base size room
    have sizeEq : remaining.toNat = size.toNat - size.toNat / 2 := Partition.remaining_exact size
    rw [loop, dite_eq_left step, Partition.loop, dite_eq_left step']
    change (read (base.toNat + size.toNat / 2)).bind _ =
      (match read mid.toNat with
        | none => none
        | some bit => (Partition.loop (fun i => read i.toNat)
          (if bit then mid else base) remaining).map (Partition.Run.prepend mid bit)).map Search.ofWord
    rw [← midEq, ← sizeEq]
    cases hit : read mid.toNat with
    | none => rfl
    | some bit =>
      let next := if bit then mid else base
      have nextEq : next.toNat = (if bit then mid.toNat else base.toNat) := by
        cases bit <;> rfl
      have fit : next.toNat + remaining.toNat < 2^64 := by
        rw [nextEq, midEq, sizeEq]
        split <;> omega
      rw [Option.bind_some, ← nextEq, loop_word read next remaining (by omega) fit]
      change _ = ((Partition.loop (fun i => read i.toNat) next remaining).map
        (Partition.Run.prepend mid bit)).map Search.ofWord
      cases Partition.loop (fun i => read i.toNat) next remaining <;> rfl
  · have step' : ¬ 1 < size := fun h => step (stepWord.mp h)
    have increment : (base + 1).toNat = base.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    rw [loop, dite_eq_right step, Partition.loop, dite_eq_right step']
    cases found : read base.toNat with
    | none => rfl
    | some bit => cases bit <;> simp [Search.ofWord, increment]
termination_by size.toNat
decreasing_by exact Partition.shrink size step'

theorem search_word (read : Probe) (size : Nat) (room : size < 2^64) :
    search read size =
      (Partition.machine (fun i => read i.toNat) size.toUInt64).map Search.ofWord := by
  by_cases empty : size = 0
  · subst size
    rfl
  · have length : size.toUInt64.toNat = size := Nat.mod_eq_of_lt room
    have positive : size.toUInt64 ≠ 0 := by
      intro zero
      rw [zero, UInt64.toNat_zero] at length
      exact empty length.symm
    rw [search, ite_eq_right empty, Partition.machine, ite_eq_right positive]
    have same := loop_word read 0 size.toUInt64 (by omega)
      (by simpa only [UInt64.toNat_zero, Nat.zero_add, length] using room)
    simpa only [UInt64.toNat_zero, length] using same

def probe (p : Lookup) (xs : Array Interval) (value : Nat) : Probe :=
  fun i => xs[i]?.map fun edge => Execution.invoke p ⟨Execution.bindPredicate value⟩ ⟨edge⟩

theorem probe_exact (xs : CheckedSet) (ch : Scalar) (i : Nat) (valid : i < xs.val.length) :
    probe captured xs.val.toArray ch.val i = some (decide (i < captured.cut xs.val ch)) := by
  have read := Execution.partition_precondition xs ch i valid
  rw [MatchRelA2Lookup.scalar_cast_exact] at read
  simp only [probe, List.getElem?_toArray, List.getElem?_eq_getElem valid, Option.map_some,
    read]
  rfl

theorem search_exact (xs : CheckedSet) (ch : Scalar) :
    ∃ r, search (probe captured xs.val.toArray ch.val) xs.val.toArray.size = some r ∧
      r.cut = captured.cut xs.val ch ∧
      (∀ e ∈ r.reads, ValidRead (probe captured xs.val.toArray ch.val) xs.val.length e) ∧
      r.reads.length = RustBinarySearch.comparisonCount xs.val.length := by
  simp only [List.size_toArray, search, RustBinarySearch.comparisonCount]
  have bound := RustIntervals.partitionPoint_le xs.val ch.val
  change captured.cut xs.val ch ≤ xs.val.length at bound
  by_cases empty : xs.val.length = 0
  · have cut : captured.cut xs.val ch = 0 := by omega
    exact ⟨⟨0,[]⟩, ite_eq_left empty, cut.symm, by simp, by simp [empty]⟩
  · simp only [empty, ↓reduceIte]
    exact loop_correct _ _ _ 0 _ (probe_exact xs ch) (by omega) (by simp) (Or.inl rfl) (by simpa)

def conclude (p : Lookup) (xs : Array Interval) (value cut : Nat) : Execution.Result :=
  if p.subtracts cut then
    let sub := Execution.subWithOverflow cut p.offset
    Execution.emit (.assertion sub.1 sub.2) <|
      if sub.2 then ([], .error .trap) else
        match xs[sub.1]? with
        | none => ([.index sub.1 false], .error .trap)
        | some edge =>
          let bit := Execution.comparison p value edge
          ([.index sub.1 true, .endpoint (MatchRelA1Execute.Field.read p.endpointField edge) bit, .ret bit], .ok bit)
  else ([.constant p.shortResult, .ret p.shortResult], .ok p.shortResult)

theorem conclude_exact (p : Lookup) (xs : List Interval) (v cut : Nat) :
    conclude p xs.toArray v cut =
      Execution.executeBody p 4 (if p.subtracts cut then .bb3 ⟨xs⟩ v cut else .bb4) := by
  by_cases branch : p.subtracts cut = true
  · rw [conclude, ite_eq_left branch, ite_eq_left branch]
    by_cases safe : p.offset ≤ cut
    · rw [Execution.subtraction_ok safe, Execution.continue_from 3 (Execution.bb3_success p xs v cut safe)]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
      cases read : xs[cut - p.offset]? with
      | none => rw [Execution.finish_from 2 (Execution.bb5_abort p xs v _ read)]
      | some edge =>
        rw [Execution.continue_from 2 (Execution.bb5_success p xs v _ edge read), Execution.endpoint_join]
        rfl
    · have under := Nat.lt_of_not_ge safe
      rw [Execution.subtraction_traps under, Execution.finish_from 3 (Execution.bb3_abort p xs v cut under)]
      rfl
  · rw [conclude, ite_eq_right branch, ite_eq_right branch, Execution.short_join]

structure Run where
  probes : List Read
  caller : Execution.Result

def run (p : Lookup) (xs : Array Interval) (ch : Scalar) : Option Run := do
  let value := ch.val.toUInt32.toNat
  let found ← search (probe p xs value) xs.size
  let cut := found.cut
  let events := [Execution.Event.deref value, .partitionPoint value cut,
    .switchInt (p.guardCompare.test cut p.threshold) (p.subtracts cut)]
  return ⟨found.reads, Execution.prepend events (conclude p xs value cut)⟩

theorem run_exact (xs : CheckedSet) (ch : Scalar) :
    ∃ r, run captured xs.val.toArray ch = some r ∧
      r.caller = Execution.result 7 captured xs.val ch ∧
      (∀ e ∈ r.probes, ValidRead (probe captured xs.val.toArray ch.val) xs.val.length e) ∧
      r.probes.length = RustBinarySearch.comparisonCount xs.val.length := by
  obtain ⟨s, found, cut, reads, count⟩ := search_exact xs ch
  simp only [run, MatchRelA2Lookup.scalar_cast_exact, found, bind, Option.bind]
  refine ⟨_, rfl, ?_, reads, count⟩
  rw [Execution.to_branch captured xs.val ch 4]
  simp only [conclude_exact, cut, Execution.prologue]

def contains (p : Lookup) (label : CheckedSet) (scalar : Scalar) : Option Bool :=
  (run p label.val.toArray scalar).bind (·.caller.2.toOption)

theorem contains_exact (label : CheckedSet) (scalar : Scalar) :
    contains captured label scalar = (Execution.runBody captured label.val scalar).toOption := by
  obtain ⟨r, ran, trace, _⟩ := run_exact label scalar
  rw [contains, ran, Option.bind_some, trace]
  rfl

/-- Bind the executable fields to both actual MIR bodies before allowing
the specialized callback on a captured image. -/
def decode (mir : String) : Option Lookup :=
  (Artifact.select mir).bind Renderer.decode

structure Certificate (mir : String) where
  program : Lookup
  decoded : decode mir = some program
  exactProgram : program = captured

def certify (mir : String) : Option (Certificate mir) := do
  match decoded : decode mir with
  | none => none
  | some program =>
    if exactProgram : program = captured then some ⟨program,decoded,exactProgram⟩ else none

end RegexRel.SourceMatch.Trust.PackedLabel
