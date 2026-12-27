module

public import RegexRel.SourceMatch.Trust.TypedAllSets14
public import RegexRel.RustCharsetAlphabet

/-! Typed alphabet constants and composition of the actual constructor,
complement and clipping regions. The normalized, returned makeUniverse is
the operand of subtraction/intersection. The temporary owner is dropped
after the shared loan ends. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirAlphabet14

open MirInterval14 (U32)
open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (Ref fresh borrow push handle release replace read)
open RustCharsetPrimitives (alphabetIntervals u32Max)

def ascii : List WordInterval := [⟨⟨0,by decide⟩,⟨127,by decide⟩⟩]
def unicode : List WordInterval :=
  [⟨⟨0,by decide⟩,⟨55295,by decide⟩⟩,⟨⟨57344,by decide⟩,⟨1114111,by decide⟩⟩]

def scalarIntervals : Alphabet → List WordInterval
  | .ascii => ascii
  | .unicode => unicode

theorem scalar_projection (mode : Alphabet) :
    (scalarIntervals mode).map project = alphabetIntervals mode := by cases mode <;> rfl

theorem scalar_width (mode : Alphabet) : (scalarIntervals mode).length < 2^64 := by
  cases mode <;> decide

theorem normalized_words (mode : Alphabet) :
    (((MirNormalizationEntry14.sorted (scalarIntervals mode)).foldl MirNormalization14.pushValue []).reverse) =
      scalarIntervals mode := by
  cases mode <;>
    simp [MirNormalizationEntry14.sorted,scalarIntervals,ascii,unicode,
      MirNormalizationEntry14.keyCmp,MirNormalization14.pushValue,MirNormalization14.adjacent,
      MirNormalization14.saturatingOne]

def makeUniverse (owner : Nat) (mode : Alphabet) : Option Vector := do
  let constructed ← MirNormalizationEntry14.body (fresh owner (scalarIntervals mode))
  return fresh (owner+3) constructed.loop.value

theorem universe_exact (owner : Nat) (mode : Alphabet) :
    makeUniverse owner mode = some (fresh (owner+3) (scalarIntervals mode)) := by
  obtain ⟨receipt,ran,_,finished,_⟩ := MirNormalizationEntry14.body_exact
    (fresh owner (scalarIntervals mode)) (scalarIntervals mode) rfl rfl (scalar_width mode)
  rw [makeUniverse,ran]
  change some (fresh (owner+3) receipt.loop.value) = _
  rw [finished.1,normalized_words]

theorem read_fresh (owner : Nat) (value : List WordInterval) :
    read (push (fresh owner value) .shared) (handle (fresh owner value) .shared) = some value := by
  exact MirBorrow14.read_new (fresh owner value) .shared

def dropTemporary (cell : Vector) (r : Ref) : Option Vector := do
  let closed ← release cell r
  replace closed none

theorem drop_exact (owner : Nat) (value : List WordInterval) :
    dropTemporary (push (fresh owner value) .shared) (handle (fresh owner value) .shared) =
      some {fresh owner value with next := 1,epoch := 1,contents := none} := by
  rw [dropTemporary,MirBorrow14.child_release]
  rfl

structure Receipt where
  universeOwner : Vector
  resultOwner : Vector
  value : List WordInterval

def complement (input : Vector) (r : Ref) (mode : Alphabet) : Option Receipt := do
  let domain ← makeUniverse (input.owner+1) mode
  let (d,owned) ← borrow domain .shared
  let result ← MirSubtract14.body owned input d r
  let dropped ← dropTemporary owned d
  return ⟨dropped,result.output,result.value⟩

def clipped (input : Vector) (r : Ref) (mode : Alphabet) : Option Receipt := do
  let domain ← makeUniverse (input.owner+1) mode
  let (d,owned) ← borrow domain .shared
  let result ← MirIntersect14.body input owned r d
  let dropped ← dropTemporary owned d
  return ⟨dropped,result.output,result.value⟩

theorem complement_exact (input : Vector) (r : Ref) (mode : Alphabet) (xs : List WordInterval)
    (live : read input r = some xs) :
    ∃ result, complement input r mode = some result ∧ result.universeOwner.contents = none ∧
      result.resultOwner.contents = none ∧
      result.value.map project = RustCharsetAlphabet.complement mode (xs.map project) := by
  let root := fresh (input.owner+1+3) (scalarIntervals mode)
  obtain ⟨receipt,ran,dead,projected⟩ := MirSubtract14.body_exact
    (push root .shared) input (handle root .shared) r (scalarIntervals mode) xs (read_fresh _ _) live
  refine ⟨⟨{root with next := 1,epoch := 1,contents := none},receipt.output,receipt.value⟩,?_,rfl,dead,?_⟩
  · rw [complement,universe_exact]
    simp only [Bind.bind,Option.bind_some]
    change (borrow root .shared).bind _ = _
    rw [show borrow root .shared = some (handle root .shared,push root .shared) from MirBorrow14.borrow_fresh _ _ _]
    change (MirSubtract14.body (push root .shared) input (handle root .shared) r).bind _ = _
    rw [ran]
    change (dropTemporary (push root .shared) (handle root .shared)).bind _ = _
    rw [drop_exact]
    rfl
  · rw [RustCharsetAlphabet.complement,projected,scalar_projection]

theorem clipped_exact (input : Vector) (r : Ref) (mode : Alphabet) (xs : List WordInterval)
    (live : read input r = some xs) (width : xs.length < 2^64) :
    ∃ result, clipped input r mode = some result ∧ result.universeOwner.contents = none ∧
      result.resultOwner.contents = none ∧
      result.value.map project = RustCharsetAlphabet.clipped mode (xs.map project) := by
  let root := fresh (input.owner+1+3) (scalarIntervals mode)
  obtain ⟨receipt,ran,dead,projected⟩ := MirIntersect14.body_exact
    input (push root .shared) r (handle root .shared) xs (scalarIntervals mode)
    live (read_fresh _ _) width (scalar_width mode)
  refine ⟨⟨{root with next := 1,epoch := 1,contents := none},receipt.output,receipt.value⟩,?_,rfl,dead,?_⟩
  · rw [clipped,universe_exact]
    simp only [Bind.bind,Option.bind_some]
    change (borrow root .shared).bind _ = _
    rw [show borrow root .shared = some (handle root .shared,push root .shared) from MirBorrow14.borrow_fresh _ _ _]
    change (MirIntersect14.body input (push root .shared) r (handle root .shared)).bind _ = _
    rw [ran]
    change (dropTemporary (push root .shared) (handle root .shared)).bind _ = _
    rw [drop_exact]
    rfl
  · rw [RustCharsetAlphabet.clipped,projected,scalar_projection]

theorem complement_membership (input : Vector) (r : Ref) (mode : Alphabet) (xs : List WordInterval)
    (live : read input r = some xs) (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val)
    (normal : RustIntervals.Normalized (xs.map project)) :
    ∃ result, complement input r mode = some result ∧
      RustIntervals.Normalized (result.value.map project) ∧
      ∀ ch, RustIntervals.test (result.value.map project) ch =
        (mode.admits ch && !RustIntervals.test (xs.map project) ch) := by
  obtain ⟨result,ran,_,_,projected⟩ := complement_exact input r mode xs live
  refine ⟨result,ran,?_⟩
  rw [projected]
  obtain ⟨_,norm,members⟩ := RustCharsetAlphabet.complement_contract mode (xs.map project)
    (MirNormalizeLookup14.bounded xs ordered) normal
  exact ⟨norm,members⟩

end RegexRel.SourceMatch.Trust.MirAlphabet14
