module

public import RegexRel.SourceMatch.Resource.ForwardSortSliceAdmission
public import RegexRel.RustPivotSelection

/-! Executable reader for a normal branch history at a captured u32 sort
site. Partition indices are observations. The reader derives the next
slice length, remaining counter and live activations. A left call keeps
the parent on the cut, while either loop continuation keeps one frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortBranch

open ForwardSortDepth (QuickCut Active Stack SliceCut)
open ForwardSortFrames (Image quickFuel)

inductive Step where
  | left (partition : Nat)
  | right (partition : Nat)
  | equalPrefix (partition : Nat)
  deriving Repr

inductive Tip where
  | current | network | heap | choose
  deriving Repr

def Tip.enabled (tip : Tip) (words fuel : Nat) : Bool :=
  match tip with
  | .current => true
  | .network => decide (words ≤ 32)
  | .heap => decide (32 < words ∧ fuel = 0)
  | .choose => decide (32 < words ∧ 0 < fuel)

structure Branch (tip : Tip) (words fuel : Nat) where
  copies : Nat
  remainingWords : Nat
  remainingFuel : Nat
  enabled : tip.enabled remainingWords remainingFuel = true
  words_fit : remainingWords ≤ words
  fuel_fit : remainingFuel ≤ fuel
  cut : QuickCut words fuel copies

def run (tip : Tip) (words fuel : Nat) : List Step → Option (Branch tip words fuel)
  | [] =>
    if enabled : tip.enabled words fuel then
      some ⟨1, words, fuel, enabled, le_rfl, le_rfl, .here words fuel⟩
    else none
  | step :: rest => do
    if ready : 32 < words ∧ 0 < fuel then
      match step with
      | .left mid =>
        if valid : mid < words then do
          let child ← run tip mid (fuel - 1) rest
          return ⟨1 + child.copies, child.remainingWords, child.remainingFuel, child.enabled,
            child.words_fit.trans valid.le, child.fuel_fit.trans (Nat.sub_le ..),
            .call ready.1 valid (by omega) child.cut⟩
        else none
      | .right mid | .equalPrefix mid =>
        if valid : mid < words then do
          let tail ← run tip (words - (mid + 1)) (fuel - 1) rest
          return ⟨tail.copies, tail.remainingWords, tail.remainingFuel, tail.enabled,
            tail.words_fit.trans (Nat.sub_le ..), tail.fuel_fit.trans (Nat.sub_le ..),
            .next ready.1 (by omega) (by omega) tail.cut⟩
        else none
    else none

theorem Branch.native_room {tip : Tip} {words fuel : Nat} (path : Branch tip words fuel)
    (width : words < 2^61) (counter : fuel ≤ 120) :
    path.remainingWords < 2^61 ∧ path.remainingFuel ≤ 120 :=
  ⟨path.words_fit.trans_lt width, path.fuel_fit.trans counter⟩

theorem remaining_llvm {fuel : Nat} (nonzero : 0 < fuel) (counter : fuel ≤ 120) :
    (BitVec.ofNat 32 fuel - 1).toNat = fuel - 1 := by
  have actual : (BitVec.ofNat 32 fuel).toNat = fuel := Nat.mod_eq_of_lt (by omega)
  have one : (1 : BitVec 32).toNat = 1 := rfl
  have positive : (1 : BitVec 32) ≤ BitVec.ofNat 32 fuel := by
    rw [BitVec.le_def, actual, one]
    exact nonzero
  rw [BitVec.toNat_sub_of_le positive, actual, one]

def indexLess (values : List Nat) (left right : Nat) : Bool :=
  match values[left]?, values[right]? with
  | some a, some b => decide (a < b)
  | _, _ => false

/-- At the first quicksort call the ancestor pointer is null. The pure
pivot selector determines the pivot on the actual numeric words. The
ordinary partition places precisely the strictly smaller words to its left. -/
def firstPartition (values : List Nat) : Option Nat := do
  let chosen ← RustPivotSelection.choosePivot (indexLess values) values.length
  let pivot ← values[chosen.index]?
  return (values.filter (fun value => decide (value < pivot))).length

theorem first_partition {values : List Nat} (wide : 32 < values.length) :
    ∃ mid, firstPartition values = some mid ∧ mid < values.length := by
  have enough : 8 ≤ values.length := by omega
  obtain ⟨chosen, selected, _⟩ :=
    RustPivotSelection.choosePivot_valid (indexLess values) values.length enough
  obtain ⟨pivot, seen, _⟩ :=
    RustPivotSelection.choosePivot_represented (indexLess values) values chosen enough selected
  refine ⟨(values.filter (fun value => decide (value < pivot))).length, by simp [firstPartition, selected, seen], ?_⟩
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨pivot, List.mem_of_getElem? seen, by simp⟩

theorem first_left_total {values : List Nat} (wide : 32 < values.length) :
    ∃ mid observed, firstPartition values = some mid ∧
      run .current values.length (quickFuel values.length) [.left mid] = some observed ∧
      observed.copies = 2 ∧ observed.remainingWords = mid := by
  obtain ⟨mid, chosen, valid⟩ := first_partition wide
  have log : 1 ≤ values.length.log2 :=
    (Nat.le_log2 (by omega : values.length ≠ 0)).2 (by omega)
  have fuel : 0 < quickFuel values.length := by unfold quickFuel; omega
  let observed : Branch .current values.length (quickFuel values.length) :=
    ⟨2, mid, quickFuel values.length - 1, rfl, valid.le, Nat.sub_le ..,
      .call wide valid (by omega) (.here ..)⟩
  refine ⟨mid, observed, chosen, ?_, rfl, rfl⟩
  simp [run, Tip.enabled, wide, fuel, valid, observed]

structure At (img : Image) (words : Nat) (name : String) where
  used : Nat
  cut : Stack img words name used

structure Measured (img : Image) (words : Nat) where
  used : Nat
  cut : SliceCut img words used

def once (img : Image) (words : Nat) (name : String) : Option (At img words name) :=
  match loaded : img.functions name with
  | none => none
  | some frame => some ⟨1 * frame.bytes, .here loaded .once⟩

def Tip.symbol (tip : Tip) : Option String :=
  match tip with
  | .current => none
  | .network => some "18small_sort_networkmNv"
  | .heap => some "8heapsort8heapsortmNv"
  | .choose => some "12choose_pivotmNv"

def quick (img : Image) (words : Nat) (tip : Tip) (history : List Step) :
    Option (At img words img.quick) := do
  let path ← run tip words (quickFuel words) history
  match loaded : img.functions img.quick with
  | none => none
  | some frame =>
    let active : Active img words img.quick path.copies := .quick rfl path.cut
    match tip.symbol with
    | none => return ⟨path.copies * frame.bytes, .here loaded active⟩
    | some symbol =>
      let choices := Image.withoutSelf img.quick frame
      let child ← choices.find? (fun name => name.contains symbol)
      if edge : child ∈ choices then do
        let tail ← once img words child
        return ⟨path.copies * frame.bytes + tail.used, .call loaded active edge tail.cut⟩
      else none

/-- Read the entry branch from the actual initialized length. Insertion
uses its direct edges. The large arm names a cut through ipnsort and an
observed quicksort branch history, including a network or heap terminal
when its width and counter select that arm. -/
def measure (img : Image) (words : Nat) (tip : Tip) (history : List Step) :
    Option (Measured img words) := do
  match entry : img.functions img.entry with
  | none => none
  | some frame =>
    if tiny : words < 2 then
      if history.isEmpty && tip.symbol.isNone then
        some ⟨frame.bytes, .here entry⟩
      else none
    else if small : words ≤ 20 then do
      guard (history.isEmpty && tip.symbol.isNone)
      let taken ← once img words img.insertion
      return ⟨frame.bytes + taken.used, .insertion entry (by omega) small taken.cut⟩
    else
      match large : img.functions img.large with
      | none => none
      | some largeFrame =>
        if caller : img.quick ∈ Image.withoutSelf img.large largeFrame then do
          let taken ← quick img words tip history
          let sum := 1 * largeFrame.bytes + taken.used
          let cut : Stack img words img.large sum := .call large .once caller taken.cut
          return ⟨frame.bytes + sum, .large entry (by omega) cut⟩
        else none

open SourceRelation SourceRelation.Checked
open ForwardSortImage (Plan)
open ForwardRepresentativeStorage (Site)
open BudgetedHeaders (Limit)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open ForwardSortAdmission (words callerCost workerPrefix)

theorem insertion_total {img : ForwardSortFrames.Image} {plan : Plan} {n : Nat}
    (decoded : ForwardSortImage.getPlan img = some plan)
    (lo : 2 ≤ n) (hi : n ≤ 20) :
    ∃ observed, measure img n .current [] = some observed := by
  obtain ⟨frame, entry, next⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨insertion, hasCost, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨insertFrame, known, _⟩ := Option.bind_eq_some_iff.mp hasCost
  refine ⟨⟨frame.bytes + 1 * insertFrame.bytes, .insertion entry lo hi (.here known .once)⟩, ?_⟩
  simp [measure, Nat.not_lt.mpr lo, hi, Tip.symbol, once, guard]
  split
  next missing => rw [entry] at missing; contradiction
  next current found =>
    cases Option.some.inj (entry.symm.trans found)
    split
    next missing => rw [known] at missing; contradiction
    next inserted found =>
      cases Option.some.inj (known.symm.trans found)
      rfl

theorem paid {pin : Canonical.Capture} {llvm : String} {img : ForwardSortFrames.Image} {plan : Plan}
    {early : Bool} {a : Limit} {l : Launch} {p : Price} {st : Site p.graphs.query}
    (selected : ForwardSortSliceImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (fit : ForwardSortSliceAdmission.SiteFits pin plan early a l p st)
    {tip : Tip} {steps : List Step}
    {observed : Measured img (words st.labels)}
    (_read : measure img (words st.labels) tip steps = some observed) :
    callerCost a.fees + workerPrefix plan p.graphs.query + observed.used ≤ a.stack :=
  ForwardSortSliceAdmission.paid_sort_stack selected decoded fit observed.cut

theorem reached_insertion {pin : Canonical.Capture} {llvm : String} {img : ForwardSortFrames.Image} {plan : Plan}
    {early : Bool} {a : Limit} {l : Launch} {p : Price} {st : Site p.graphs.query}
    (selected : ForwardSortSliceImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (fit : ForwardSortSliceAdmission.SiteFits pin plan early a l p st)
    (small : words st.labels ≤ 20) :
    ∃ observed, measure img (words st.labels) .current [] = some observed ∧
      callerCost a.fees + workerPrefix plan p.graphs.query + observed.used ≤ a.stack := by
  have got : ForwardSortImage.getPlan img = some plan := by
    simpa [ForwardSortSliceImage.decode, selected] using decoded
  obtain ⟨observed, reader⟩ := insertion_total got (ForwardSortAdmission.length_ge_two st.labels) small
  exact ⟨observed, reader, paid selected decoded fit reader⟩

end RegexRel.SourceMatch.Resource.ForwardSortBranch
