module

public import RegexRel.MatchRelD1MirConstructDecode
public import RegexRel.RustAntimirovSearch

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

open RustAntimirovSearch (Plan NormalReg)
open MatchRelD1MirConstruct (kindTag)

structure Image where
  singletonNull : Nat
  leftEmpty : Nat
  rightEmpty : Nat
  groupEmpty : Nat
  absorbTail : Nat
  identityTail : Nat
  thenEmpty : Nat

def tag : Plan → Nat
  | .empty => 0
  | .leaf _ => 1
  | .union _ _ => 2
  | .many _ => 3
  | .thenAll _ _ => 4

def empty : Plan := .empty

def singleton (image : Image) (key : NormalReg) : Plan :=
  if kindTag key.val = image.singletonNull then .empty else .leaf key

def union (image : Image) (left right : Plan) : Plan :=
  if tag left = image.leftEmpty then right
  else if tag right = image.rightEmpty then left else .union left right

/-- The filtered vector receives each nonempty owned child in iterator
order. Length dispatch avoids allocating a new Rc for the single child. -/
def many (image : Image) (children : List Plan) : Plan :=
  match children.filter (fun child => decide (tag child ≠ image.groupEmpty)) with
  | [] => .empty
  | [child] => child
  | a :: b :: rest => .many (a :: b :: rest)

def thenAll (image : Image) (head : Plan) (tail : NormalReg) : Plan :=
  if kindTag tail.val = image.absorbTail then .empty
  else if kindTag tail.val = image.identityTail then head
  else if tag head = image.thenEmpty then .empty else .thenAll head tail

theorem many_forwards_single (image : Image) (children : List Plan) (one : Plan)
    (survivor : children.filter (fun child => decide (tag child ≠ image.groupEmpty)) = [one]) :
    many image children = one := by rw [many,survivor]

theorem left_union_bypasses_allocation (image : Image) (left right : Plan)
    (tagged : tag left = image.leftEmpty) : union image left right = right := by
  simp [union,tagged]

end RegexRel.MatchRelD3MirRawConstruct
