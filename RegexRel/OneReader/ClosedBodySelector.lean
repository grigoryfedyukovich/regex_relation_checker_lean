import RegexRel.OneReader.ValueParserCharSwitchAudit
import RegexRel.OneReader.ClosedStack

namespace RegexRel.OneReader.ClosedStack
open ClosedImage ValueMemory

/-- The ordinary core interpreter switches on integer words. Nine
parser bodies have an audited character-to-u32 lowering. A failed
normalization refuses the call, preserving the original audit. -/
def selectedCode (b : Body) : Option (List Code) := do
  if parserCharSwitchAllowed b.capture then
    let raw ← readRawProgram b.capture.text
    (raw.map (normalizeRawCharSwitch b.locals.lookup)).mapM
      (RawBlock.lower (normalizedLocals b.locals))
  else return b.code

def makeFrame (b : Body) (code : List Code) (fuel : Nat) (args : List Val) (s : Store) : Frame :=
  ⟨0,code,fuel,0,enter (width b) args s,finish (width b)⟩

def arguments (b : Body) (args : List Val) : Bool :=
  match signatureDecls b.capture.signature with
  | none => false
  | some names => names.map Prod.fst == (List.range args.length).map Nat.succ &&
    decide (args.length < width b)

/-- Check the arity against the pinned signature. The call starts at the
first block, with the same frame width for argument passing and return. -/
def select (pin img : Array String) (fuel : Nat) (n : String) (args : List Val) (s : Store) :
    Option Frame := do
  let b ← directBody pin img n
  let g ← selectedCode b
  if arguments b args && parserTypedAuditGate b.capture img g then
    return makeFrame b g fuel args s
  else none

theorem select_spec {pin img fuel n args s f}
    (h : select pin img fuel n args s = some f) :
    ∃ b g, directBody pin img n = some b ∧ selectedCode b = some g ∧ arguments b args = true ∧
      f = makeFrame b g fuel args s ∧ directFrameAllowed n b.capture = true ∧
      parserTypedAuditGate b.capture img f.code = true ∧ f.pc = 0 := by
  simp only [select,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨b,found,g,lower,h⟩ := h
  split at h
  · rename_i ok
    cases Option.some.inj h
    have spec := directBody_checked found
    exact ⟨b,g,found,lower,(Bool.and_eq_true_iff.mp ok).1,rfl,spec.1,(Bool.and_eq_true_iff.mp ok).2,rfl⟩
  · contradiction

theorem select_present {pin img n b g args}
    (found : directBody pin img n = some b) (lower : selectedCode b = some g)
    (gate : parserTypedAuditGate b.capture img g = true) (valid : arguments b args = true)
    (fuel : Nat) (s : Store) :
    select pin img fuel n args s = some (makeFrame b g fuel args s) := by
  simp [select,found,lower,gate,valid]

theorem argument_of_selected {pin img fuel n args s f i v}
    (h : select pin img fuel n args s = some f)
    (given : args[i]? = some v) :
    ∃ b, directBody pin img n = some b ∧ f.initial (i+1) = push (width b) v ∧
      parent (width b) f.initial = s ∧ f.finish = finish (width b) := by
  obtain ⟨b,_,found,_,valid,rfl,_⟩ := select_spec h
  have fit : args.length < width b := by
    unfold arguments at valid
    split at valid
    · contradiction
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have lt := (List.getElem?_eq_some_iff.mp given).choose
  exact ⟨b,found,argument s (by omega) given,parent_enter _ _ _,rfl⟩

end RegexRel.OneReader.ClosedStack
