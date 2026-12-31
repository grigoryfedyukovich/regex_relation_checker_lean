import RegexRel.OneReader.GroupSccNextAltModel
import RegexRel.OneReader.GroupSccNextRepeatLayer
import RegexRel.OneReader.ParserAtomNextGroupWorld

namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- Explicit caller-local budgets. The executable dispatcher below accepts
one budget schedule, so proof witnesses can choose per-call bounds instead
of claiming a guessed uniform bound. No budget selector computes a parser
result or receives any model value. -/
structure SccLocalBudget where
  cursorBlocks : Nat
  cursorDepth : Nat
  atomClip : Nat
  atomClass : Nat
  atomBlocks : Nat
  braceNumber : Nat
  braceBlocks : Nat
  repeatBlocks : Nat
  concatBlocks : Nat
  altBlocks : Nat

abbrev SccBudgetSchedule := Nat → Id → Val → SccLocalBudget

def sccTestBudget : SccLocalBudget := ⟨30,8,3000,3000,200,1000,1000,1000,4000,4000⟩

/-- Translate the complete parser owner into the private leaf world and
back across the *actual* alt callback. Both owner equalities are verified;
only mutable cursor state may change, not input, entries or outer config. -/
def sccRebaseAlt (invoke : Invoke) (input : String) (config : Val) : ParserAtomLeaves.AltCall :=
  fun s => do
    let beginPos ← readPos s
    guard (ValueEquality.same s (ClassParser.ownerValue input beginPos))
    let (v,t) ← invoke .alt (Owner input beginPos config)
    let stop ← readPos t
    guard (ValueEquality.same t (Owner input stop config))
    return (v,ClassParser.ownerValue input stop)

theorem sccRebaseAlt_exact (invoke : Invoke) (input : String) (config : Val)
    (pos stop : Nat) (v : Val)
    (actual : invoke .alt (Owner input pos config) = some (v,Owner input stop config)) :
    sccRebaseAlt invoke input config (ClassParser.ownerValue input pos) =
      some (v,ClassParser.ownerValue input stop) := by
  have a : readPos (ClassParser.ownerValue input pos) = some pos := rfl
  have b : readPos (Owner input stop config) = some stop := rfl
  simp [sccRebaseAlt,a,actual,b]

def sccAtom (img : Array String) (budget : SccLocalBudget) (invoke : Invoke) (owner : Val) :
    Option (Val × Val) := do
  let .node "Parser" [.str input,_,.nat pos,config] := owner | none
  guard (ValueEquality.same owner (Owner input pos config))
  let (v,t) ← ParserAtomLeaves.runAtomWithAlt img budget.atomClip budget.atomClass budget.atomBlocks
    (sccRebaseAlt invoke input config) (ClassParser.ownerValue input pos) config
  let next ← readPos t
  guard (ValueEquality.same t (ClassParser.ownerValue input next))
  return (v,Owner input next config)

theorem sccAtom_exact {img : Array String} (budget : SccLocalBudget) (invoke : Invoke)
    (input : String) (config : Val) (pos stop : Nat) (v : Val)
    (actual : ParserAtomLeaves.runAtomWithAlt img budget.atomClip budget.atomClass budget.atomBlocks
      (sccRebaseAlt invoke input config) (ClassParser.ownerValue input pos) config =
      some (v,ClassParser.ownerValue input stop)) :
    sccAtom img budget invoke (Owner input pos config) = some (v,Owner input stop config) := by
  have actualPos : readPos (ClassParser.ownerValue input stop) = some stop := rfl
  simp [sccAtom,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,actual,actualPos]

/-- One recursive interpreter dispatch: every parser instruction body
is obtained from its capture-checked reader; recursion decreases on
depth, including atom→alt. There are no model-valued stubs. The old
fixed execute is used only for the three already-proved cursor bodies. -/
def sccDispatch (img : Array String) (maxRepeat : Nat) (schedule : SccBudgetSchedule) : Nat → Invoke
  | 0,_,_ => none
  | depth+1,id,owner =>
    let child := sccDispatch img maxRepeat schedule depth
    let budget := schedule (depth+1) id owner
    match id with
    | .atom => sccAtom img budget child owner
    | .repeat => checkedRepeat img child
        (checkedBraceCallback img maxRepeat budget.braceNumber budget.braceBlocks) budget.repeatBlocks owner
    | .concat => checkedConcatWithInvoke img child budget.concatBlocks owner
    | .alt => checkedAltWithInvoke img child budget.altBlocks owner
    | .peek | .bump | .offset => execute fixed {} budget.cursorBlocks budget.cursorDepth id owner

def sccCheck (img : Array String) : Bool :=
  checkFixed img && repeatHintGate img && Brace.syntaxCheck img && ParserAtomLeaves.groupCheck img

def checkedScc (img : Array String) (maxRepeat : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (id : Id) (owner : Val) : Option (Val × Val) :=
  if sccCheck img then sccDispatch img maxRepeat schedule depth id owner else none

theorem checkedScc_refused {img : Array String} (bad : sccCheck img = false)
    (limit depth : Nat) (schedule : SccBudgetSchedule) (id : Id) (owner : Val) :
    checkedScc img limit schedule depth id owner = none := by simp [checkedScc,bad]

theorem checkedScc_noDepth {img : Array String} (limit : Nat) (schedule : SccBudgetSchedule)
    (id : Id) (owner : Val) : checkedScc img limit schedule 0 id owner = none := by
  unfold checkedScc; split <;> rfl

theorem sccDispatch_repeat (img : Array String) (maxRepeat : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (owner : Val) :
    sccDispatch img maxRepeat schedule (depth+1) .repeat owner =
      checkedRepeat img (sccDispatch img maxRepeat schedule depth)
        (checkedBraceCallback img maxRepeat (schedule (depth+1) .repeat owner).braceNumber
          (schedule (depth+1) .repeat owner).braceBlocks) (schedule (depth+1) .repeat owner).repeatBlocks owner := rfl

theorem sccDispatch_concat (img : Array String) (maxRepeat : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (owner : Val) :
    sccDispatch img maxRepeat schedule (depth+1) .concat owner =
      checkedConcatWithInvoke img (sccDispatch img maxRepeat schedule depth)
        (schedule (depth+1) .concat owner).concatBlocks owner := rfl

theorem sccDispatch_alt (img : Array String) (maxRepeat : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (owner : Val) :
    sccDispatch img maxRepeat schedule (depth+1) .alt owner =
      checkedAltWithInvoke img (sccDispatch img maxRepeat schedule depth)
        (schedule (depth+1) .alt owner).altBlocks owner := rfl

end RegexRel.OneReader.ParserGroup
