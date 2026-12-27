module

public import RegexRel.SourceMatch.Trust.MirClassPublish14
public import RegexRel.SourceMatch.Trust.MirShorthandDispatch14

/-! A typed interval-vector encoding of the actual class values produced
by the parser. The leaves call Interval::new and consume its returned
interval through the admitted logical Box/Vec contract. Recursive union,
intersection, complement and universe calls execute the typed set loops.
Normalized interval cardinality discharges every intermediate machine
width bound. This encodes a class value; it does not replace the scanner. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassEncode14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (fresh borrow push handle)
open MatchRelB2MirEndpoint (Address)
open RustCharsetPrimitives (u32Max)
open RustCharsetAlphabet (Encodable encodeClass)
open MirInterval14 (U32)

def words (i : Interval) : Option WordInterval := do
  if h : i.lo < 2^32 then
    if k : i.hi < 2^32 then some ⟨⟨i.lo,h⟩,⟨i.hi,k⟩⟩ else none
  else none

theorem words_exact (i : Interval) (ordered : i.lo ≤ i.hi) (bounded : i.hi ≤ u32Max) :
    ∃ w, words i = some w ∧ project w = i ∧ w.lo.val ≤ w.hi.val := by
  have hi : i.hi < 2^32 := by
    unfold u32Max at bounded
    omega
  have lo := Nat.lt_of_le_of_lt ordered hi
  refine ⟨⟨⟨i.lo,lo⟩,⟨i.hi,hi⟩⟩,?_,?_,ordered⟩
  · change i.lo < 4294967296 at lo
    change i.hi < 4294967296 at hi
    simp [words,lo,hi]
  · cases i; rfl

def range (a : Address) (owner : Nat) (i : Interval) : Option (List WordInterval) := do
  let w ← words i
  let live ← MirShorthand14.buildItem w
  let (_,vec) ← MirCharsetConstruct14.pack (MirShorthandDispatch14.layout 8)
    (MirBox14.fresh owner (MirShorthandDispatch14.address a)) live
  let result ← MirNormalizationEntry14.body vec
  return result.loop.value

theorem range_exact (a : Address) (owner : Nat) (i : Interval)
    (ordered : i.lo ≤ i.hi) (bounded : i.hi ≤ u32Max) :
    ∃ xs, range a owner i = some xs ∧
      xs.map project = RustCharsetNormalize.normalizeIntervals u32Max [i] ∧ xs.length ≤ 1 := by
  obtain ⟨w,represented,projected,order⟩ := words_exact i ordered bounded
  let vec := fresh (owner+1) [w]
  obtain ⟨receipt,ran,_,_,normalized⟩ :=
    MirNormalizationEntry14.body_exact vec [w] rfl rfl (by change 1 < 2^64; decide)
  have exactValue : receipt.loop.value.map project = RustCharsetNormalize.normalizeIntervals u32Max [i] := by
    rw [normalized,List.map_singleton,projected,MatchRelA3Charset.pinned_normalize_exact]
  refine ⟨receipt.loop.value,?_,exactValue,?_⟩
  · unfold range
    rw [represented]
    simp only [Bind.bind,Option.bind_some]
    rw [MirShorthand14.item_exact w order]
    simp only [Option.bind_some]
    rw [MirCharsetConstruct14.pack_exact _ _ _ _ (MirShorthandDispatch14.address_guard a owner 8)]
    simp only [Option.bind_some]
    change (MirNormalizationEntry14.body vec).bind _ = _
    rw [ran]
    rfl
  · have one : (RustCharsetNormalize.normalizeIntervals u32Max [i]).length ≤ 1 := by
      have count := MirClassFold14.fold_length u32Max [] (RustCharsetNormalize.sortIntervals [i])
      simpa [RustCharsetNormalize.normalizeIntervals,RustCharsetNormalize.sortIntervals] using count
    rw [← exactValue] at one
    simpa using one

def combine (owner : Nat) (intersect : Bool) (xs ys : List WordInterval) : Option (List WordInterval) := do
  let (l,left) ← borrow (fresh owner xs) .shared
  let (r,right) ← borrow (fresh (owner+1) ys) .shared
  let out ← if intersect then
      (MirIntersect14.body left right l r).map (·.value)
    else (MirUnion14.body left right l r).map (·.value)
  let _ ← MirAlphabet14.dropTemporary left l
  let _ ← MirAlphabet14.dropTemporary right r
  return out

theorem combine_exact (owner : Nat) (intersect : Bool) (xs ys : List WordInterval)
    (width : xs.length+ys.length < 2^64) :
    ∃ out, combine owner intersect xs ys = some out ∧ out.map project =
      if intersect then RustCharsetIntersection.intersect (xs.map project) (ys.map project)
      else RustCharsetUnion.union u32Max (xs.map project) (ys.map project) := by
  let left := fresh owner xs
  let right := fresh (owner+1) ys
  cases intersect
  · obtain ⟨result,ran,_,exactValue⟩ := MirUnion14.body_exact
      (push left .shared) (push right .shared) (handle left .shared) (handle right .shared)
      xs ys (MirAlphabet14.read_fresh _ _) (MirAlphabet14.read_fresh _ _) width
    refine ⟨result.value,?_,exactValue⟩
    unfold combine
    rw [show borrow left .shared = some (handle left .shared,push left .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Bind.bind,Option.bind_some]
    rw [show borrow right .shared = some (handle right .shared,push right .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some,Bool.false_eq_true,if_false,ran,Option.map_some]
    rw [MirAlphabet14.drop_exact,MirAlphabet14.drop_exact]
    rfl
  · obtain ⟨result,ran,_,exactValue⟩ := MirIntersect14.body_exact
      (push left .shared) (push right .shared) (handle left .shared) (handle right .shared)
      xs ys (MirAlphabet14.read_fresh _ _) (MirAlphabet14.read_fresh _ _) (by omega) (by omega)
    refine ⟨result.value,?_,exactValue⟩
    unfold combine
    rw [show borrow left .shared = some (handle left .shared,push left .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Bind.bind,Option.bind_some]
    rw [show borrow right .shared = some (handle right .shared,push right .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some,if_true,ran,Option.map_some]
    rw [MirAlphabet14.drop_exact,MirAlphabet14.drop_exact]
    rfl

def domainAction (owner : Nat) (mode : Alphabet) (invert : Bool) (xs : List WordInterval) :
    Option (List WordInterval) :=
  (MirClassPublish14.applyAction (if invert then .complement else .clip) owner mode xs).map (·.value)

theorem domain_exact (owner : Nat) (mode : Alphabet) (invert : Bool) (xs : List WordInterval)
    (width : xs.length < 2^64) :
    ∃ out, domainAction owner mode invert xs = some out ∧ out.map project =
      if invert then RustCharsetAlphabet.complement mode (xs.map project)
      else RustCharsetAlphabet.clipped mode (xs.map project) := by
  obtain ⟨result,ran,_,_,_,exactValue⟩ := MirClassPublish14.action_exact owner mode xs invert width
  exact ⟨result.value,by rw [domainAction,ran]; rfl,exactValue⟩

def universeWords (owner : Nat) (mode : Alphabet) : Option (List WordInterval) := do
  let vec ← MirAlphabet14.makeUniverse owner mode
  let (_,out) ← MirVectorLoans14.moveOut vec
  return out

theorem universe_exact (owner : Nat) (mode : Alphabet) :
    universeWords owner mode = some (MirAlphabet14.scalarIntervals mode) := by
  rw [universeWords,MirAlphabet14.universe_exact]
  simp only [Bind.bind,Option.bind_some]
  rw [MirVectorLoans14.move_exact _ _ rfl rfl]
  rfl

def encode (a : Address) (mode : Alphabet) : Nat → CharClass → Option (List WordInterval)
  | owner,.interval i =>
    if i.lo ≤ i.hi then (range a owner i).bind (domainAction (owner+4) mode false)
    else some []
  | owner,.union x y => do
    let xs ← encode a mode (owner+1) x
    let ys ← encode a mode (owner+2) y
    combine (owner+3) false xs ys
  | owner,.inter x y => do
    let xs ← encode a mode (owner+1) x
    let ys ← encode a mode (owner+2) y
    combine (owner+3) true xs ys
  | owner,.complement x => (encode a mode (owner+1) x).bind (domainAction (owner+2) mode true)
  | owner,.universal => universeWords owner mode

theorem projected_count (mode : Alphabet) (set : CharClass) (xs : List WordInterval)
    (fits : Encodable set) (projected : xs.map project = encodeClass mode set) : xs.length ≤ 2^32 := by
  obtain ⟨bounded,normal,_⟩ := RustCharsetAlphabet.encode_class_correct mode set fits
  have count := MatchRelA3Charset.normalized_interval_count _ bounded normal
  rw [← projected,List.length_map] at count
  exact count

theorem encode_exact (a : Address) (mode : Alphabet) (owner : Nat) (set : CharClass)
    (fits : Encodable set) :
    ∃ out, encode a mode owner set = some out ∧ out.map project = encodeClass mode set := by
  induction set generalizing owner with
  | interval i =>
    by_cases ordered : i.lo ≤ i.hi
    · obtain ⟨xs,ran,projected,len⟩ := range_exact a owner i ordered fits
      obtain ⟨out,ranP,projP⟩ := domain_exact (owner+4) mode false xs (by omega)
      refine ⟨out,?_,?_⟩
      · simp [encode,ordered,ran,ranP]
      · simpa [encodeClass,ordered,projected] using projP
    · refine ⟨[],?_,?_⟩ <;> simp [encode,encodeClass,ordered]
  | union x y ihX ihY =>
    obtain ⟨xs,ranX,projX⟩ := ihX (owner+1) fits.1
    obtain ⟨ys,ranY,projY⟩ := ihY (owner+2) fits.2
    have lx := projected_count mode x xs fits.1 projX
    have ly := projected_count mode y ys fits.2 projY
    obtain ⟨out,ran,proj⟩ := combine_exact (owner+3) false xs ys (by omega)
    exact ⟨out,by simp [encode,ranX,ranY,ran,Bind.bind,Option.bind_some],
      by simpa [encodeClass,projX,projY] using proj⟩
  | inter x y ihX ihY =>
    obtain ⟨xs,ranX,projX⟩ := ihX (owner+1) fits.1
    obtain ⟨ys,ranY,projY⟩ := ihY (owner+2) fits.2
    have lx := projected_count mode x xs fits.1 projX
    have ly := projected_count mode y ys fits.2 projY
    obtain ⟨out,ran,proj⟩ := combine_exact (owner+3) true xs ys (by omega)
    exact ⟨out,by simp [encode,ranX,ranY,ran,Bind.bind,Option.bind_some],
      by simpa [encodeClass,projX,projY] using proj⟩
  | complement x ih =>
    obtain ⟨xs,ranX,projX⟩ := ih (owner+1) fits
    have count := projected_count mode x xs fits projX
    obtain ⟨out,ran,proj⟩ := domain_exact (owner+2) mode true xs (by omega)
    exact ⟨out,by simp [encode,ranX,ran],by simpa [encodeClass,projX] using proj⟩
  | universal =>
    exact ⟨MirAlphabet14.scalarIntervals mode,universe_exact owner mode,MirAlphabet14.scalar_projection mode⟩

end RegexRel.SourceMatch.Trust.MirClassEncode14
