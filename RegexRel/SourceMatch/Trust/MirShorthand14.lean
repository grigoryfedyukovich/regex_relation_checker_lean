module

public import RegexRel.SourceMatch.Trust.MirArrayBox14

/-! Typed digit, word and whitespace constructors. The array constructors
consume the live Interval::new results in their captured order before
transferring the array; the actual Vec is normalized. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirShorthand14

open MirNormalization14 (WordInterval Vector project)
open MirInterval14 (U32)
open MirBox14 (Layout Usize)
open RustCharsetPrimitives (digits word space wordRaw spaceRaw)

def buildItem (i : WordInterval) : Option WordInterval := do
  let .interval a b ← MirInterval14.result (MirInterval14.entry i.lo i.hi) | none
  return ⟨a,b⟩

theorem item_exact (i : WordInterval) (ordered : i.lo.val ≤ i.hi.val) :
    buildItem i = some i := by
  rw [buildItem,MirInterval14.return_exact,if_pos ordered]
  cases i
  rfl

def buildItems : List WordInterval → Option (List WordInterval)
  | [] => some []
  | i::rest => do
    let v ← buildItem i
    let vs ← buildItems rest
    return v::vs

theorem items_exact (xs : List WordInterval) (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) :
    buildItems xs = some xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [buildItems,item_exact i (ordered i (by simp)),ih (fun j h => ordered j (List.mem_cons_of_mem _ h))]
    rfl

structure Receipt where
  box : MirArrayBox14.Box
  normalizer : MirNormalizationEntry14.FullReceipt

def build (layout : Layout) (owner : Nat) (address : Usize) (count : Nat) (constants : List WordInterval) :
    Option Receipt := do
  let items ← buildItems constants
  let (dead,vec) ← MirArrayBox14.pack layout owner address count items
  let normalized ← MirNormalizationEntry14.body vec
  return ⟨dead,normalized⟩

theorem build_exact (layout : Layout) (owner : Nat) (address : Usize) (count : Nat)
    (constants : List WordInterval) (ordered : ∀ i ∈ constants, i.lo.val ≤ i.hi.val)
    (length : constants.length = count) (width : count < 2^64)
    (admitted : MirBox14.admissible layout (MirArrayBox14.pointer (MirArrayBox14.fresh owner address count)) = true) :
    ∃ result, build layout owner address count constants = some result ∧
      result.box.header.live = false ∧ result.box.payload = none ∧
      result.normalizer.source.contents = none ∧
      result.normalizer.loop.value.map project = RustCharsetNormalize.normalizeIntervals RustCharsetPrimitives.u32Max (constants.map project) := by
  let vec := MirBorrow14.fresh (owner+1) constants
  obtain ⟨rec,ran,dead,_,output⟩ := MirNormalizationEntry14.body_exact vec constants rfl rfl (by rwa [length])
  refine ⟨⟨MirArrayBox14.dead (MirArrayBox14.fresh owner address count),rec⟩,?_,rfl,rfl,dead,?_⟩
  · rw [build,items_exact constants ordered]
    change (MirArrayBox14.pack layout owner address count constants).bind _ = _
    rw [MirArrayBox14.pack_exact layout owner address count constants length admitted]
    change (MirNormalizationEntry14.body vec).bind _ = _
    rw [ran]
    rfl
  · rw [output,MatchRelA3Charset.pinned_normalize_exact]

def wordConstants : List WordInterval :=
  [⟨⟨48,by decide⟩,⟨57,by decide⟩⟩,⟨⟨65,by decide⟩,⟨90,by decide⟩⟩,
   ⟨⟨95,by decide⟩,⟨95,by decide⟩⟩,⟨⟨97,by decide⟩,⟨122,by decide⟩⟩]

def spaceConstants : List WordInterval :=
  [⟨⟨9,by decide⟩,⟨13,by decide⟩⟩,⟨⟨32,by decide⟩,⟨32,by decide⟩⟩]

theorem word_constants : wordConstants.map project = wordRaw := rfl
theorem space_constants : spaceConstants.map project = spaceRaw := rfl

def asciiWord (layout : Layout) (owner : Nat) (address : Usize) : Option Receipt :=
  build layout owner address 4 wordConstants

def asciiSpace (layout : Layout) (owner : Nat) (address : Usize) : Option Receipt :=
  build layout owner address 2 spaceConstants

def asciiDigits (layout : Layout) (owner : Nat) (address : Usize) : Option MirCharsetConstruct14.RangeReceipt :=
  MirCharsetConstruct14.fromInterval layout owner address ⟨48,by decide⟩ ⟨57,by decide⟩

theorem word_exact (layout : Layout) (owner : Nat) (address : Usize)
    (admitted : MirBox14.admissible layout (MirArrayBox14.pointer (MirArrayBox14.fresh owner address 4)) = true) :
    (asciiWord layout owner address).map (fun r => r.normalizer.loop.value.map project) = some word := by
  obtain ⟨rec,ran,_,_,_,output⟩ := build_exact layout owner address 4 wordConstants
    (by simp [wordConstants]) rfl (by decide) admitted
  rw [asciiWord,ran]
  simp [output,word_constants,word]

theorem space_exact (layout : Layout) (owner : Nat) (address : Usize)
    (admitted : MirBox14.admissible layout (MirArrayBox14.pointer (MirArrayBox14.fresh owner address 2)) = true) :
    (asciiSpace layout owner address).map (fun r => r.normalizer.loop.value.map project) = some space := by
  obtain ⟨rec,ran,_,_,_,output⟩ := build_exact layout owner address 2 spaceConstants
    (by simp [spaceConstants]) rfl (by decide) admitted
  rw [asciiSpace,ran]
  simp [output,space_constants,space]

theorem digits_exact (layout : Layout) (owner : Nat) (address : Usize)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    (asciiDigits layout owner address).map (fun r => r.normalizer.loop.value.map project) = some digits := by
  rw [asciiDigits,MirCharsetConstruct14.range_projection layout owner address _ _ admitted]
  rfl

end RegexRel.SourceMatch.Trust.MirShorthand14
