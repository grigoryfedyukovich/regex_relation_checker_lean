module

public import RegexRel.MatchRelA1Execute

@[expose] public section
namespace RegexRel.MatchRelA1Lookup

open MatchRelA1Image MatchRelA1Execute

inductive Call where
  | partitionPoint | checkedIndex
  deriving DecidableEq, Repr

inductive Argument where
  | sliceRef | intervalRef | wordIndex | boolean
  | predicate (input result : Argument)

def Call.signature : Call → List Argument × Argument
  | .partitionPoint => ([.sliceRef, .predicate .intervalRef .boolean], .wordIndex)
  | .checkedIndex => ([.sliceRef, .wordIndex], .intervalRef)

def callOf : Block → Option Call
  | .partition .. => some .partitionPoint
  | .index .. => some .checkedIndex
  | _ => none

/-- Cataloguing all blocks also covers any branches taken by the interpreter. -/
def calls (p : Image) : List Call := p.blocks.filterMap callOf

theorem call_catalog_complete {p : Image} {k : Nat} {b : Block} {call : Call}
    (located : p.blocks[k]? = some b) (ran : callOf b = some call) :
    call ∈ calls p :=
  List.mem_filterMap.mpr ⟨b, List.mem_of_getElem? located, ran⟩

theorem partition_signature (v : Local .slice) (c : Closure) (k : Nat) :
    (callOf (.partition v c k)).map Call.signature =
      some ([.sliceRef, .predicate .intervalRef .boolean], .wordIndex) := rfl

theorem checked_index_signature (v : Local .slice) (i : Local .index) (k bad : Nat) :
    (callOf (.index v i k bad)).map Call.signature =
      some ([.sliceRef, .wordIndex], .intervalRef) := rfl

/-- The hand-authored structured model of the lookup and its captured closure. -/
def lookupImage : RawImage :=
  ⟨0, [
    .project 0 1,
    .cast 2 2,
    .partition 1 0 3,
    .guard 4 .gt 0 4 7,
    .subtract 4 1 5 8,
    .index 1 5 6 8,
    .endpoint 6 3 .finish .ge,
    .ret false,
    .trap
  ], [⟨6, 3, .start, .le⟩]⟩

def characterA : Scalar := ⟨97, by decide⟩

def changedBlock (pc : Nat) (block : RawBlock) : RawImage :=
  {lookupImage with blocks := lookupImage.blocks.set pc block}

def changedClosure (body : RawClosure) : RawImage :=
  {lookupImage with closures := [body]}

theorem lookup_image_accepted :
    (decode lookupImage).isSome = true ∧
    (decode lookupImage).map calls = some [.partitionPoint, .checkedIndex] := by
  decide +kernel

/-- T02 covers both changed executions and rejected malformed images. -/
theorem lookup_mutations :
    let xs := [Interval.mk 97 97]
    let ch := characterA
    run 7 lookupImage xs ch = .ok true ∧
    run 7 (changedClosure ⟨6, 3, .start, .lt⟩) xs ch = .ok false ∧
    run 7 (changedBlock 6 (.endpoint 6 3 .finish .gt)) xs ch = .ok false ∧
    run 7 (changedBlock 3 (.guard 4 .ge 0 4 7)) [] ch = .error .trap ∧
    run 7 (changedBlock 4 (.subtract 4 0 5 8)) xs ch = .error .trap ∧
    run 7 (changedBlock 3 (.guard 4 .gt 0 7 4)) xs ch = .ok false ∧
    (decode (changedBlock 3 (.guard 4 .gt 0 9 7))).isNone = true ∧
    (decode (changedBlock 2 (.partition 0 0 3))).isNone = true ∧
    (decode (changedBlock 2 (.partition 1 1 3))).isNone = true ∧
    (decode (changedClosure ⟨6, 2, .start, .le⟩)).isNone = true := by
  repeat' first | apply And.intro | rfl

end RegexRel.MatchRelA1Lookup
