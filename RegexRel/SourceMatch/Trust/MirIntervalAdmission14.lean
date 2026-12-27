module

public import RegexRel.SourceMatch.Trust.MirInterval14
public import RegexRel.SourceMatch.Fix04.PublicPinBodies

/-! Bind the local interpreter to actual emitted statements: the complete
Interval::new body and the char casts and first-party call in from_interval
bb1. The rendering is deliberately narrow, so a changed operand, local,
assignment, cast, or successor does not receive this certificate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirIntervalAdmission14

open PublicPin (Body Block Bound)
open MirFrame14 (Operand Frame)
open MirInterval14

def digits (i : Nat) : String :=
  match i with
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3"
  | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7"
  | _ => toString i

def localName (i : Nat) : String := "_" ++ digits i

def renderOperand : Operand → String
  | .copy k => "copy " ++ localName k
  | .move k => "move " ++ localName k

def renderInstr : Instr → String
  | .le k a b => localName k ++ " = Le(" ++ renderOperand a ++ ", " ++ renderOperand b ++ ");"
  | .interval k a b => localName k ++ " = Interval { start: " ++ renderOperand a ++ ", end: " ++ renderOperand b ++ " };"
  | .castChar k a => localName k ++ " = " ++ renderOperand a ++ " as u32 (IntToInt);"

def renderTerm : Terminator → String
  | .switchBool x j k => "switchInt(" ++ renderOperand x ++ ") -> [0: bb" ++ digits j ++ ", otherwise: bb" ++ digits k ++ "];"
  | .panic => "_4 = panic(const \"assertion failed: start <= end\") -> unwind unreachable;"
  | .ret => "return;"

def blockShape (b : Block) : List String × String := (b.statements,b.terminator)

def rendered : List (List String × String) :=
  code.map fun b => (b.ops.map renderInstr,renderTerm b.term)

def parentShape : List String × String :=
  ([renderInstr (.castChar 6 (.copy 1)),renderInstr (.castChar 7 (.copy 2))],
    "_5 = Interval::new(" ++ renderOperand (.move 6) ++ ", " ++ renderOperand (.move 7) ++
      ") -> [return: bb2, unwind unreachable];")

def select (template : Body) (bs : List Body) : Option Body := do
  let [b] := bs.filter (·.signature == template.signature) | none
  return b

def constructorShape (b : Body) : Bool :=
  b.signature == PublicPin.pin29140.signature && b.occurrences == 1 &&
    b.blocks.map blockShape == rendered

def callShape (b : Body) : Bool :=
  b.signature == PublicPin.pin29484.signature && b.occurrences == 1 &&
    b.blocks[1]?.map blockShape == some parentShape

theorem ctor_rendered : constructorShape PublicPin.pin29140 = true := by decide +kernel
theorem call_rendered : callShape PublicPin.pin29484 = true := by decide +kernel

structure Image (rows : List String) where
  ctor : Body
  parent : Body
  ctorSelected : select PublicPin.pin29140 Fix04.PublicPin.pinBodies = some ctor
  parentSelected : select PublicPin.pin29484 Fix04.PublicPin.pinBodies = some parent
  ctorBound : Bound ctor rows
  parentBound : Bound parent rows
  ctorShape : constructorShape ctor = true
  callerShape : callShape parent = true

def load (rows : List String) : Option (Image rows) :=
  match hc : select PublicPin.pin29140 Fix04.PublicPin.pinBodies with
  | none => none
  | some ctor =>
    match hp : select PublicPin.pin29484 Fix04.PublicPin.pinBodies with
    | none => none
    | some parent =>
      if h : ctor.check rows = true ∧ parent.check rows = true ∧
          constructorShape ctor = true ∧ callShape parent = true then
        some ⟨ctor,parent,hc,hp,PublicPin.Body.check_iff.mp h.1,
          PublicPin.Body.check_iff.mp h.2.1,h.2.2.1,h.2.2.2⟩
      else none

theorem Image.code_exact (im : Image rows) :
    im.ctor.codeAt rows = im.ctor.program ∧ im.ctor.blocks.map blockShape = rendered := by
  refine ⟨im.ctorBound.code,?_⟩
  have h := im.ctorShape
  simp only [constructorShape,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2

theorem Image.caller_exact (im : Image rows) :
    im.parent.codeAt rows = im.parent.program ∧
      im.parent.blocks[1]?.map blockShape = some parentShape := by
  refine ⟨im.parentBound.code,?_⟩
  have h := im.callerShape
  simp only [callShape,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2

/-- Checked capture plus full typed execution and the exact taken blocks. -/
theorem Image.constructor_execution (im : Image rows) (lo hi : U32) :
    im.ctor.blocks.map blockShape = rendered ∧
    run code 2 0 (entry lo hi) =
      if lo.val ≤ hi.val then some (.returned (.interval lo hi),successFrame lo hi,[0,2])
      else some (.panicked,cleared lo hi,[0,1]) :=
  ⟨im.code_exact.2,complete lo hi⟩

/-- Checked caller region; the callee's returned interval is installed in
    _5, and the two moved uint32 locals are no longer live. -/
theorem Image.first_party_transfer (im : Image rows) (lo hi : Scalar) :
    im.parent.blocks[1]?.map blockShape = some parentShape ∧
    fromCall (charEntry lo hi) =
      if lo.val ≤ hi.val then some (callFrame lo hi) else none :=
  ⟨im.caller_exact.2,child_call_exact lo hi⟩

end RegexRel.SourceMatch.Trust.MirIntervalAdmission14
