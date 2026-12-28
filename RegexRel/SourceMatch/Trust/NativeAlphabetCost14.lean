module

public import RegexRel.SourceMatch.Trust.NativeDotDomain14
public import RegexRel.SourceMatch.Trust.MirPaidClassPublish14
public import RegexRel.SourceMatch.Trust.NativeSharedState14

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetCost14

open NativeDomainOwners14 (State Storage reserve)
open NativeDotDomain14 (layout capacity mark)
open MirPaid14 (Meter Exec)
open MirPaidClassPublish14 (request domainTrace)
open ClassPublicationTimeline (domainSlots)
open NativeLoan14 (Place)
open NativeNormalize14 (registered view footprint)
open NativeSuffix14 (Fence header)
open MirNormalization14 (WordInterval project)

def copy (s : State) (mode : Alphabet) (index : Nat) : Option (State × Place) := do
  let t := (layout mode index).scratch
  let (p, reserved) ← reserve s t
  let items ← NativeConstants14.initialized (.alphabet mode)
  let bytes ← NativeSet14.publish reserved.bytes (t.region s) (view p) items
  return (⟨bytes, reserved.owners⟩, p)

def measure (s : State) (p : Place) : Option Nat := do
  let items ← NativeNormalize14.read s.bytes s.owners p
  return (MirNormalizationEntry14.sorted items).length

def finish (s : State) (src : Place) (mode : Alphabet) (index : Nat) : Option (State × Place) := do
  let (d, reserved) ← reserve s (layout mode index).domain
  let (bytes, owners) ← NativeNormalize14.run reserved.bytes reserved.owners src d
  return (⟨bytes, owners⟩, d)

/-- A stopped execution retains the real heap at its most recent accepted
operation. A copy refusal has the original heap; a reserve refusal has
the initialized scratch vector. -/
structure Result where
  state : State
  journal : Exec Place

def stopped (m : Meter) (cursor : Nat) (paid : List ParserClassTimeline.Cut)
    (op : ParserClassTimeline.Cut) (s : State) : Result :=
  ⟨s, ⟨paid, .error ⟨op, .publish cursor :: m.parents⟩⟩⟩

def copySort (cursor raw n : Nat) : List ParserClassTimeline.Cut :=
  [request cursor .copyDomain (raw + n), request cursor .sortDomain (raw + n)]

/-- The copy and sort requests have identical occupancy. Once the copy fits,
the sort can measure the copied vector before reserving its destination.
The release checkpoint has lower occupancy than the destination request. -/
def run (m : Meter) (cursor raw : Nat) (s : State) (mode : Alphabet) (index : Nat) : Result :=
  let n := capacity mode
  if m.bytes < 8 * (raw + n) then
    stopped m cursor [] (request cursor .copyDomain (raw + n)) s
  else
    match copy s mode index with
    | none => ⟨s, (MirPaid14.lift none).prepend [request cursor .copyDomain (raw + n)]⟩
    | some (scratch, src) =>
      match measure scratch src with
      | none => ⟨scratch, (MirPaid14.lift none).prepend (copySort cursor raw n)⟩
      | some count =>
        let next := request cursor .reserveDomain (raw + n + count)
        if m.bytes < 8 * (raw + n + count) then
          stopped m cursor (copySort cursor raw n) next scratch
        else
          match finish scratch src mode index with
          | none => ⟨scratch, (MirPaid14.lift none).prepend (copySort cursor raw n ++ [next])⟩
          | some (after, d) => ⟨after, (MirPaid14.pure d).prepend
            (copySort cursor raw n ++ [next, request cursor .releaseInput (raw + n)])⟩

theorem capacity_eq (mode : Alphabet) : capacity mode = domainSlots mode := by cases mode <;> rfl

theorem raw_eq (mode : Alphabet) :
    NativeConstants14.raw (.alphabet mode) = MirAlphabet14.scalarIntervals mode := by cases mode <;> rfl

theorem copy_denied (m : Meter) (cursor raw : Nat) (s : State) (mode : Alphabet) (index : Nat)
    (short : m.bytes < 8 * (raw + capacity mode)) :
    run m cursor raw s mode index =
      stopped m cursor [] (request cursor .copyDomain (raw + capacity mode)) s := by
  simp [run, short]

private theorem reserve_reheap {s after : State} {t : Storage} {p : Place} {bytes : MirIntervalBytes14.Heap}
    (ran : reserve s t = some (p, after))
    (head : VecPayload14.vacant bytes t.header 3 = true)
    (payload : VecPayload14.vacant bytes t.data t.capacity = true) :
    reserve ⟨bytes, s.owners⟩ t = some (p, ⟨bytes, after.owners⟩) := by
  unfold reserve at ran ⊢
  split at ran
  · contradiction
  · obtain ⟨⟨p', m⟩, allocated, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    simp [head, payload, Storage.region] at *
    simp [allocated]

private theorem identity_words {a b : List WordInterval} (equal : a.map project = b.map project) : a = b := by
  apply List.map_injective_iff.mpr _ equal
  intro x y eq
  cases x with
  | mk xl xh =>
    cases y with
    | mk yl yh =>
      have lo : xl = yl := Fin.ext (congrArg Interval.lo eq)
      have hi : xh = yh := Fin.ext (congrArg Interval.hi eq)
      cases lo
      cases hi
      rfl

structure Staged (s after : State) (mode : Alphabet) (index : Nat) (d : Place) (scratch : State)
    (src : Place) : Prop where
  copied : copy s mode index = some (scratch, src)
  measured : measure scratch src = some (capacity mode)
  finished : finish scratch src mode index = some (after, d)
  loaded : NativeNormalize14.read scratch.bytes scratch.owners src = some (MirAlphabet14.scalarIntervals mode)
  normalized : NativeNormalize14.read after.bytes after.owners d = some (MirAlphabet14.scalarIntervals mode)
  source : src.address = (layout mode index).scratch.header
  slots : ∀ q, q ≠ (layout mode index).scratch.header →
    scratch.owners.atAddress q = s.owners.atAddress q
  bytes : ∀ q, ¬ footprint src ((layout mode index).scratch.region s) q → scratch.bytes q = s.bytes q

/-- Factor the real native make execution through the physical scratch
copy and a measurement of its sorted words. -/
theorem staged {s after : State} {mode : Alphabet} {index : Nat} {d : Place}
    (made : NativeDomainOwners14.make s (layout mode index) mode none = some (after, d)) :
    ∃ (scratch : State) (src : Place), Staged s after mode index d scratch src := by
  unfold NativeDomainOwners14.make at made
  obtain ⟨⟨src, one⟩, first, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨dst, two⟩, second, made⟩ := Option.bind_eq_some_iff.mp made
  simp only [Option.all_none, ite_true] at made
  obtain ⟨⟨bytes, memory⟩, built, eq⟩ := Option.bind_eq_some_iff.mp made
  cases eq
  have out := NativeConstants14.output built
  obtain ⟨_, outWords, outRead, outValue⟩ := out
  have wordEq : outWords = MirAlphabet14.scalarIntervals mode :=
    identity_words (outValue.trans (MirAlphabet14.scalar_projection mode).symm)
  unfold NativeConstants14.run at built
  obtain ⟨sr, srcReg, built⟩ := Option.bind_eq_some_iff.mp built
  rw [NativeConstants14.initialized_exact] at built
  change (if sr.capacity = (NativeConstants14.raw (.alphabet mode)).length then
    (NativeSet14.publish two.bytes sr (view src) (NativeConstants14.raw (.alphabet mode))).bind
      (fun array => NativeNormalize14.run array two.owners src d) else none) = _ at built
  split at built
  · obtain ⟨array, published, normalized⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, srcEq, firstReg, _, _⟩ := NativeDomainOwners14.reserve_spec first
    obtain ⟨_, dstEq, secondReg, _, preserve⟩ := NativeDomainOwners14.reserve_spec second
    obtain ⟨a, slot, _⟩ := NativeHeapGuard14.locate_registered firstReg
    have found := (NativeLoan14.locate_sound slot).1
    have srcReg' : registered two.owners src = _ :=
      (NativeHeapGuard14.registered_frame (preserve src.address (by simp [found]))).trans firstReg
    have assigned := Option.some.inj (srcReg'.symm.trans srcReg)
    subst sr
    let scratch : State := ⟨array, one.owners⟩
    have oneBytes := (NativeDomainOwners14.reserve_spec first).1
    have twoBytes := (NativeDomainOwners14.reserve_spec second).1.trans oneBytes
    rw [twoBytes] at published
    have copied : copy s mode index = some (scratch, src) := by
      simp [copy, first, NativeConstants14.initialized_exact, oneBytes, published, scratch]
    have loaded : NativeNormalize14.read scratch.bytes scratch.owners src =
        some (MirAlphabet14.scalarIntervals mode) := by
      simp [scratch, NativeNormalize14.read, firstReg, NativeSet14.published published, raw_eq]
    have measured : measure scratch src = some (capacity mode) := by
      rw [measure, loaded]
      change some (MirNormalizationEntry14.sorted (MirAlphabet14.scalarIntervals mode)).length = _
      rw [MirNormalizationEntry14.sorted, List.length_mergeSort, ← raw_eq]
      rfl
    obtain ⟨a, b, sr, dr, items, r, aLoc, bLoc, aPayload, bPayload, sep, _⟩ :=
      NativeNormalize14.run_spec normalized
    have srcR : sr = (layout mode index).scratch.region s := by
      have reg : registered two.owners src = some sr := by simp [registered, aLoc, aPayload]
      exact Option.some.inj (reg.symm.trans srcReg)
    have dstR : dr = (layout mode index).domain.region one := by
      have reg : registered two.owners d = some dr := by simp [registered, bLoc, bPayload]
      exact Option.some.inj (reg.symm.trans secondReg)
    subst sr
    subst dr
    have off (q : Nat) (inside : footprint d ((layout mode index).domain.region one) q) :
        array q = one.bytes q := by
      rw [oneBytes]
      exact NativeHeapGuard14.publish_frame published
        (NativeHeapGuard14.footprint_disjoint (NativeHeapGuard14.separate_symm sep) inside)
    have vacancies : VecPayload14.vacant one.bytes (layout mode index).domain.header 3 = true ∧
        VecPayload14.vacant one.bytes (layout mode index).domain.data (layout mode index).domain.capacity = true := by
      have check := second
      unfold reserve at check
      split at check
      · contradiction
      · rename_i pass
        have both : (VecPayload14.vacant one.bytes (layout mode index).domain.header 3 &&
            VecPayload14.vacant one.bytes (layout mode index).domain.data (layout mode index).domain.capacity) =
            true := by
          cases h : (VecPayload14.vacant one.bytes (layout mode index).domain.header 3 &&
              VecPayload14.vacant one.bytes (layout mode index).domain.data (layout mode index).domain.capacity)
          · simp [h] at pass
          · rfl
        simpa only [Bool.and_eq_true] using both
    have head : VecPayload14.vacant array (layout mode index).domain.header 3 = true := by
      have v := (VecPayload14.vacant_iff _ _ _).mp vacancies.1
      rw [VecPayload14.vacant_iff]
      intro j lt
      rw [off]
      · exact v j lt
      · apply Or.inl
        rw [dstEq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩
    have payload : VecPayload14.vacant array (layout mode index).domain.data (layout mode index).domain.capacity = true := by
      have v := (VecPayload14.vacant_iff _ _ _).mp vacancies.2
      rw [VecPayload14.vacant_iff]
      intro j lt
      rw [off]
      · exact v j lt
      · exact Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _⟩
    have finished : finish scratch src mode index = some (⟨bytes, memory⟩, d) := by
      change (reserve ⟨array, one.owners⟩ (layout mode index).domain).bind _ = _
      simp only [reserve_reheap second head payload, Option.bind_some, normalized]
      rfl
    have slots (q : Nat) (diff : q ≠ (layout mode index).scratch.header) :
        one.owners.atAddress q = s.owners.atAddress q := by
      have rs := first
      unfold reserve at rs
      split at rs
      · contradiction
      · obtain ⟨⟨p, m⟩, allocated, eq⟩ := Option.bind_eq_some_iff.mp rs
        cases eq
        exact (NativeLoan14.allocate_spec allocated).2.2.2.2 q diff
    exact ⟨scratch, src, copied, measured, finished, loaded, wordEq ▸ outRead,
      congrArg Place.address srcEq, slots,
      fun q off => NativeHeapGuard14.publish_frame published off⟩
  · contradiction

theorem reserve_denied {s after : State} {mode : Alphabet} {index : Nat} {d : Place}
    {scratch : State} {src : Place} (trace : Staged s after mode index d scratch src)
    (m : Meter) (cursor raw : Nat)
    (copyFits : 8 * (raw + capacity mode) ≤ m.bytes)
    (short : m.bytes < 8 * (raw + capacity mode + capacity mode)) :
    run m cursor raw s mode index = stopped m cursor (copySort cursor raw (capacity mode))
      (request cursor .reserveDomain (raw + capacity mode + capacity mode)) scratch := by
  simp [run, Nat.not_lt.mpr copyFits, trace.copied, trace.measured, short]

theorem accepts {s after : State} {mode : Alphabet} {index : Nat} {d : Place}
    {scratch : State} {src : Place} (trace : Staged s after mode index d scratch src)
    (m : Meter) (cursor raw : Nat) (fits : 8 * (raw + capacity mode + capacity mode) ≤ m.bytes) :
    run m cursor raw s mode index = ⟨after, ⟨domainTrace cursor raw mode, .ok (some d)⟩⟩ := by
  have copyFits : 8 * (raw + capacity mode) ≤ m.bytes := by omega
  simp only [run, ite_eq_right (Nat.not_lt.mpr copyFits), trace.copied, trace.measured,
    ite_eq_right (Nat.not_lt.mpr fits), trace.finished]
  rw [capacity_eq]
  rfl

/-- The native path admits exactly the typed cuts and either stops at the
same request and call path or returns the vector with the typed words.
The typed owner number and the native place identity are independent. -/
theorem agrees {s after : State} {mode : Alphabet} {index : Nat} {d : Place}
    {scratch : State} {src : Place} (trace : Staged s after mode index d scratch src)
    (m : Meter) (cursor raw owner : Nat) :
    let native := (run m cursor raw s mode index).journal
    let typed := MirPaidClassPublish14.domain m cursor owner raw mode
    native.admitted = typed.admitted ∧
      native.output.map (Option.map (fun _ => MirBorrow14.fresh (owner + 3) (MirAlphabet14.scalarIntervals mode))) =
        typed.output := by
  dsimp only
  rw [MirPaidClassPublish14.domain_exact]
  by_cases early : m.bytes < 8 * (raw + capacity mode)
  · rw [copy_denied m cursor raw s mode index early]
    have short : m.bytes < 8 * (raw + domainSlots mode) := by simpa [capacity_eq] using early
    simp [domainTrace, Journal.walk, Journal.issue, MirPaid14.Meter.fails, ParserClassTimeline.denied,
      request, ClassPublicationTimeline.Cut.bytes, short, stopped, Journal.context, capacity_eq, Except.map]
  · have copyFits := Nat.le_of_not_gt early
    have low : ¬ m.bytes < 8 * (raw + domainSlots mode) := by simpa [capacity_eq] using early
    by_cases later : m.bytes < 8 * (raw + capacity mode + capacity mode)
    · rw [reserve_denied trace m cursor raw copyFits later]
      have high : m.bytes < 8 * (raw + domainSlots mode + domainSlots mode) := by
        simpa [capacity_eq] using later
      simp [domainTrace, Journal.walk, Journal.issue, MirPaid14.Meter.fails, ParserClassTimeline.denied,
        request, ClassPublicationTimeline.Cut.bytes, low, high, stopped, copySort, Journal.context,
        Journal.Receipt.prepend, capacity_eq, Except.map]
    · rw [accepts trace m cursor raw (Nat.le_of_not_gt later)]
      have high : ¬ m.bytes < 8 * (raw + domainSlots mode + domainSlots mode) := by
        simpa [capacity_eq] using later
      simp [domainTrace, Journal.walk, Journal.issue, MirPaid14.Meter.fails, ParserClassTimeline.denied,
        request, ClassPublicationTimeline.Cut.bytes, low, high, Journal.Receipt.prepend,
        MirPaid14.pure, Journal.Receipt.pure, Except.map]

/-- Use the live loan to obtain both the initialized raw length and the
reserved raw capacity. The journal charges the latter. -/
structure AccumulatorResult where
  rawLength : Nat
  rawCapacity : Nat
  execution : Result

def runBorrowed (m : Meter) (cursor : Nat) (s : State) (ptr : NativeLoan14.Pointer)
    (mode : Alphabet) (index : Nat) : Option AccumulatorResult := do
  let r ← registered s.owners ptr.place
  let items ← NativeSharedState14.readShared s.bytes s.owners ptr
  return ⟨items.length, r.capacity, run m cursor r.capacity s mode index⟩

theorem borrowed_exact {s : State} {ptr : NativeLoan14.Pointer} {r : NativeSet14.Region} {items : List WordInterval}
    (m : Meter) (cursor : Nat) (mode : Alphabet) (index : Nat)
    (reg : registered s.owners ptr.place = some r)
    (read : NativeSharedState14.readShared s.bytes s.owners ptr = some items) :
    runBorrowed m cursor s ptr mode index =
      some ⟨items.length, r.capacity, run m cursor r.capacity s mode index⟩ := by
  simp [runBorrowed, reg, read]

theorem succeeds {s : State} {kept : List Place} {mode : Alphabet} {limit index : Nat}
    (m : Meter) (cursor raw : Nat)
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (above : limit ≤ header index) (positive : 0 < index) (bound : mark mode index ≤ 2^64)
    (fits : 8 * (raw + capacity mode + capacity mode) ≤ m.bytes) :
    ∃ (after scratch : State) (d src : Place),
      run m cursor raw s mode index = ⟨after, ⟨domainTrace cursor raw mode, .ok (some d)⟩⟩ ∧
      NativeDotDomain14.Receipt s kept mode index after d ∧ Staged s after mode index d scratch src := by
  obtain ⟨after, d, made, receipt⟩ := NativeDotDomain14.succeeds valid fence above positive bound
  obtain ⟨scratch, src, trace⟩ := staged made
  exact ⟨after, scratch, d, src, accepts trace m cursor raw fits, receipt, trace⟩

private theorem shared_frame {s after : State} {ptr : NativeLoan14.Pointer} {r : NativeSet14.Region}
    {items : List WordInterval} (live : NativeFrameGuard14.LiveShared s.owners ptr)
    (reg : registered s.owners ptr.place = some r)
    (read : NativeSharedState14.readShared s.bytes s.owners ptr = some items)
    (same : after.owners.atAddress ptr.place.address = s.owners.atAddress ptr.place.address)
    (bytes : ∀ q, footprint ptr.place r q → after.bytes q = s.bytes q) :
    NativeFrameGuard14.LiveShared after.owners ptr ∧
      NativeSharedState14.readShared after.bytes after.owners ptr = some items := by
  have still := live.memory same
  rw [NativeSharedState14.readShared_eq live] at read
  have decoded : NativeSet14.read s.bytes r (view ptr.place) = some items := by
    simpa [NativeNormalize14.read, reg] using read
  have reg' := (NativeHeapGuard14.registered_frame same).trans reg
  refine ⟨still, ?_⟩
  rw [NativeSharedState14.readShared_eq still]
  simpa [NativeNormalize14.read, reg'] using NativeHeapGuard14.read_frame decoded bytes

/-- The accumulator remains readable through its original live loan for
both denial cuts and for the completed native domain phase. -/
theorem preserves_borrowed {s after scratch : State} {kept : List Place} {mode : Alphabet}
    {index limit : Nat} {d src : Place} {ptr : NativeLoan14.Pointer} {r : NativeSet14.Region}
    {items : List WordInterval}
    (receipt : NativeDotDomain14.Receipt s kept mode index after d)
    (trace : Staged s after mode index d scratch src)
    (fence : Fence s.bytes s.owners kept limit) (above : limit ≤ header index)
    (member : ptr.place ∈ kept) (live : NativeFrameGuard14.LiveShared s.owners ptr)
    (reg : registered s.owners ptr.place = some r)
    (read : NativeSharedState14.readShared s.bytes s.owners ptr = some items)
    (m : Meter) (cursor : Nat) :
    let result := (run m cursor r.capacity s mode index).state
    NativeFrameGuard14.LiveShared result.owners ptr ∧
      NativeSharedState14.readShared result.bytes result.owners ptr = some items := by
  dsimp only
  by_cases early : m.bytes < 8 * (r.capacity + capacity mode)
  · rw [copy_denied m cursor r.capacity s mode index early]
    exact ⟨live, read⟩
  · by_cases late : m.bytes < 8 * (r.capacity + capacity mode + capacity mode)
    · rw [reserve_denied trace m cursor r.capacity (Nat.le_of_not_gt early) late]
      have ends := fence.bounds ptr.place member r reg
      have diff : ptr.place.address ≠ (layout mode index).scratch.header := by
        change ptr.place.address ≠ header index
        omega
      apply shared_frame live reg read (trace.slots _ diff)
      intro q inside
      apply trace.bytes
      rw [footprint, trace.source]
      change ¬ ((header index ≤ q ∧ q < header index + 24) ∨
        (NativeSuffix14.data index ≤ q ∧ q < NativeSuffix14.data index + 8 * capacity mode))
      unfold footprint at inside
      unfold NativeSuffix14.data
      omega
    · rw [accepts trace m cursor r.capacity (Nat.le_of_not_gt late)]
      exact shared_frame live reg read (receipt.slots _ member) (receipt.bytes _ member _ reg)

end RegexRel.SourceMatch.Trust.NativeAlphabetCost14
