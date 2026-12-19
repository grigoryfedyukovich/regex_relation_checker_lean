module

public import RegexRel.MatchRelD3MirOrderRefine

@[expose] public section
namespace RegexRel.MatchRelD1MirConstruct

open RustResidualAlgebra (Reg)

inductive Leaf where
  | null
  | eps
  deriving DecidableEq

def Leaf.reg : Leaf → Reg
  | .null => .null
  | .eps => .eps

structure Image where
  absorbTag : Nat
  skipConcatTag : Nat
  absorbed : Leaf
  emptyConcat : Leaf
  skipAltTag : Nat
  emptyAlt : Leaf
  swapThen : Bool

def kindTag : Reg → Nat
  | .null => 0
  | .eps => 1
  | .atom _ => 2
  | .concat _ => 3
  | .alt _ => 4
  | .star _ => 5

def concatMembers : Reg → List Reg
  | .concat inner => inner
  | r => [r]

def altMembers : Reg → List Reg
  | .alt inner => inner
  | r => [r]

/-- Model the captured ordered cursor and the owned Vec accumulator.
The absorbing branch returns immediately without consuming the suffix. -/
def scanConcat (image : Image) : List Reg → List Reg → Option (List Reg)
  | [], flat => some flat
  | r :: rest, flat =>
    if kindTag r = image.absorbTag then none
    else if kindTag r = image.skipConcatTag then scanConcat image rest flat
    else scanConcat image rest (flat ++ concatMembers r)

def scanAlt (image : Image) : List Reg → List Reg → List Reg
  | [], flat => flat
  | r :: rest, flat =>
    if kindTag r = image.skipAltTag then scanAlt image rest flat
    else scanAlt image rest (flat ++ altMembers r)

def concatImage (image : Image) (parts : List Reg) : Reg :=
  match scanConcat image parts [] with
  | none => image.absorbed.reg
  | some [] => image.emptyConcat.reg
  | some [r] => r
  | some (a :: b :: tail) => .concat (a :: b :: tail)

/-- The HashSet call is modeled by any collection that supplies exactly
the distinct structural elements. The decoded ordering sorts that output
before the length dispatch and wrapping calls. -/
def altImage (image : Image) (collect : List Reg → List Reg) (parts : List Reg) : Reg :=
  match MatchRelD3MirOrder.sortSurvivors MatchRelD3MirOrder.capturedOrder
      (collect (scanAlt image parts [])) with
  | [] => image.emptyAlt.reg
  | [r] => r
  | a :: b :: tail => .alt (a :: b :: tail)

def thenImage (image : Image) (left right : Reg) : Reg :=
  concatImage image (if image.swapThen then [right,left] else [left,right])

theorem concat_absorb_short_circuit (image : Image) (r : Reg) (rest flat : List Reg)
    (tag : kindTag r = image.absorbTag) :
    scanConcat image (r :: rest) flat = none := by simp [scanConcat,tag]

theorem alt_length_dispatch (image : Image) (collect : List Reg → List Reg)
    (parts : List Reg) (r : Reg) (survivors : collect (scanAlt image parts []) = [r]) :
    altImage image collect parts = r := by
  simp only [altImage,survivors,MatchRelD3MirOrder.sortSurvivors,List.mergeSort_singleton]

end RegexRel.MatchRelD1MirConstruct
