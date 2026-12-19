module

public import RegexRel.MatchRelD1MirConstructDecode

@[expose] public section
namespace RegexRel.MatchRelD1MirKeys

open RustResidualAlgebra (Reg)
open MatchRelD1MirConstruct (kindTag)

structure Image where
  compareOnHash : Bool
  hashMismatch : Bool
  compareOnTag : Bool
  tagMismatch : Bool
  leafEquality : Bool

mutual
  /-- Equality first checks the cached word and then compares constructor
  and payload. The supplied word function describes coherent allocations. -/
  def equal (image : Image) (word : Reg → UInt64) (a b : Reg) : Bool :=
    if decide (word a = word b) = image.compareOnHash then
      if decide (kindTag a = kindTag b) = image.compareOnTag then
        match a,b with
        | .atom as, .atom bs => decide (as = bs)
        | .concat as, .concat bs | .alt as, .alt bs => equalVector image word as bs
        | .star x, .star y => equal image word x y
        | _, _ => image.leafEquality
      else image.tagMismatch
    else image.hashMismatch
  termination_by sizeOf a

  /-- A vector key compares each corresponding residual in input order. -/
  def equalVector (image : Image) (word : Reg → UInt64) (as bs : List Reg) : Bool :=
    match as,bs with
    | [],[] => true
    | a :: as, b :: bs => equal image word a b && equalVector image word as bs
    | _,_ => false
  termination_by sizeOf as
end

/-- These effects are the ordinary standard-library hash feed calls.
The mixing implementation and collision distribution are opaque. -/
structure HashCalls (H : Type) where
  fresh : H
  writeTag : H → Nat → H
  writeWord : H → UInt64 → H
  writeVector : H → List UInt64 → H
  writeCharset : H → List Interval → H
  finish : H → UInt64

structure CachedReg where
  kind : Reg
  cached : UInt64

def regHash {H : Type} (calls : HashCalls H) (state : H) (reg : CachedReg) : H :=
  calls.writeWord state reg.cached

def formHash {H : Type} (calls : HashCalls H) (state : H)
    (form : List Reg) (word : Reg → UInt64) : H :=
  calls.writeVector state (form.map word)

def kindHash {H : Type} (calls : HashCalls H) (word : Reg → UInt64) (r : Reg) (state : H) : H :=
  let next := calls.writeTag state (kindTag r)
  match r with
  | .null | .eps => next
  | .atom ranges => calls.writeCharset next ranges
  | .concat terms | .alt terms => formHash calls next terms word
  | .star inner => regHash calls next ⟨inner,word inner⟩

def computeHash {H : Type} (calls : HashCalls H) (children : Reg → UInt64) (key : Reg) : UInt64 :=
  calls.finish (kindHash calls children key calls.fresh)

def wrap {H : Type} (calls : HashCalls H) (children : Reg → UInt64) (key : Reg) : CachedReg :=
  ⟨key,computeHash calls children key⟩

/-- Cloning the Rc preserves the projected kind and cached word. -/
def clone (value : CachedReg) : CachedReg := value

theorem wrap_hash_projection {H : Type} (calls : HashCalls H) (children : Reg → UInt64)
    (key : Reg) (state : H) :
    regHash calls state (clone (wrap calls children key)) =
      calls.writeWord state (computeHash calls children key) := rfl

theorem form_hash_projection {H : Type} (calls : HashCalls H) (state : H) (word : Reg → UInt64)
    (a b : List Reg) (same : a = b) :
    formHash calls state a word = formHash calls state b word :=
  congrArg (fun form => formHash calls state form word) same

end RegexRel.MatchRelD1MirKeys
