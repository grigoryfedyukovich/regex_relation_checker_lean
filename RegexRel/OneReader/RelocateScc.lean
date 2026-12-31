import RegexRel.OneReader.RelocateSolid
import RegexRel.OneReader.GroupSccNextRankLocal

/-! The copied-owner SCC uses an opaque configuration outside atom. The atom
itself still runs against the caller's actual configuration value, and its
recursive call crosses back to the opaque owner convention. -/
namespace RegexRel.OneReader.Relocate
open ParserGroup (Id Owner readPos sccRank sccLocalRun SccLocalBudget SccModelCall)
set_option maxRecDepth 16000

def sccOwnerPos (input : String) (cfg o : Val) : Option Nat := do
  let pos ← readPos o
  guard (ValueEquality.same o (Owner input pos cfg))
  return pos

theorem sccOwnerPos_some {input : String} {cfg o : Val} {pos : Nat} :
    sccOwnerPos input cfg o = some pos ↔ o = Owner input pos cfg := by
  constructor
  · intro h
    obtain ⟨p,_,ran⟩ := Option.bind_eq_some_iff.mp h
    by_cases matched : ValueEquality.same o (Owner input p cfg) = true
    · have same : p = pos := by simpa [guard,matched] using ran
      subst p
      exact (ValueEquality.same_iff _ _).mp matched
    · simp [guard,matched] at ran
  · rintro rfl
    have read : readPos (Owner input pos cfg) = some pos := rfl
    simp [sccOwnerPos, read, guard]

@[simp] theorem sccOwnerPos_self (input : String) (cfg : Val) (pos : Nat) :
    sccOwnerPos input cfg (Owner input pos cfg) = some pos :=
  sccOwnerPos_some.mpr rfl

/-- Change the configuration on a canonical returned owner. A malformed
owner cannot become a successful result. -/
def sccRebaseResult (input : String) (oldCfg newCfg : Val) (result : Option (Val × Val)) :
    Option (Val × Val) := do
  let (v,next) ← result
  let stop ← sccOwnerPos input oldCfg next
  return (v,Owner input stop newCfg)

theorem sccRebaseResult_some {input : String} {oldCfg newCfg v : Val}
    {result : Option (Val × Val)} {stop : Nat} :
    sccRebaseResult input oldCfg newCfg result = some (v,Owner input stop newCfg) ↔
      result = some (v,Owner input stop oldCfg) := by
  constructor
  · intro called
    obtain ⟨⟨out,next⟩,ran,called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨p,seen,equal⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨rfl,ownerEq⟩ := Prod.mk.inj (Option.some.inj equal)
    have positions : some p = some stop := congrArg readPos ownerEq
    obtain rfl := Option.some.inj positions
    simpa only [sccOwnerPos_some.mp seen] using ran
  · intro ran
    simp [sccRebaseResult,ran]

theorem sccRebaseResult_modelCall {input : String} {oldCfg newCfg : Val}
    {model : ParserSites.Result RustParserRecursive.Parsed} {result : Option (Val × Val)} :
    SccModelCall input newCfg model (sccRebaseResult input oldCfg newCfg result) ↔
      SccModelCall input oldCfg model result := by
  cases model <;> simp only [SccModelCall, sccRebaseResult_some]

/-- Expose a child of the opaque dispatcher to the old atom world, which
expects to see the real configuration on both owners. -/
def realChild (input : String) (cfg : Val) (invoke : Invoke) : Invoke := fun id o => do
  let pos ← sccOwnerPos input cfg o
  sccRebaseResult input token cfg (invoke id (Owner input pos token))

theorem realChild_iff {input : String} {cfg v : Val} {invoke : Invoke} {id : Id} {pos stop : Nat} :
    realChild input cfg invoke id (Owner input pos cfg) = some (v,Owner input stop cfg) ↔
      invoke id (Owner input pos token) = some (v,Owner input stop token) := by
  simpa only [realChild, sccOwnerPos_self, Bind.bind, Option.bind_some] using
    (sccRebaseResult_some (newCfg := cfg)
      (result := invoke id (Owner input pos token)) (stop := stop) (v := v))

theorem realChild_modelCall {input : String} {cfg : Val} {invoke : Invoke} {id : Id} {pos : Nat}
    {model : ParserSites.Result RustParserRecursive.Parsed} :
    SccModelCall input cfg model (realChild input cfg invoke id (Owner input pos cfg)) ↔
      SccModelCall input token model (invoke id (Owner input pos token)) := by
  simpa only [realChild, sccOwnerPos_self, Bind.bind, Option.bind_some] using
    (sccRebaseResult_modelCall (newCfg := cfg) (model := model)
      (result := invoke id (Owner input pos token)))

/-- The repeat's brace callback carries the same token as its parser children.
The guard makes the original owner and non-EOF position recoverable from a
reached call, so the installed callback can recover the actual config borrow. -/
def tokenBrace (img : Array String) (limit : Nat) (input : String) (numberFuel bodyFuel : Nat) :
    ParserGroup.BraceCall := fun o => do
  let pos ← sccOwnerPos input token o
  guard (decide (pos < input.toList.length))
  ParserGroup.checkedBraceCallback img limit numberFuel bodyFuel o

theorem tokenBrace_at {img : Array String} {limit : Nat} {input : String} {nf bf pos : Nat}
    (inside : pos < input.toList.length) :
    tokenBrace img limit input nf bf (Owner input pos token) =
      ParserGroup.checkedBraceCallback img limit nf bf (Owner input pos token) := by
  simp [tokenBrace, guard, inside]

theorem tokenBrace_in {img : Array String} {limit : Nat} {input : String} {nf bf : Nat}
    {o v next : Val} (called : tokenBrace img limit input nf bf o = some (v,next)) :
    ∃ pos, o = Owner input pos token ∧ pos < input.toList.length ∧
      ParserGroup.checkedBraceCallback img limit nf bf o = some (v,next) := by
  obtain ⟨pos,owner,called⟩ := Option.bind_eq_some_iff.mp called
  by_cases inside : pos < input.toList.length
  · exact ⟨pos,sccOwnerPos_some.mp owner,inside,by simpa [guard,inside] using called⟩
  · simp [guard,inside] at called

def tokenLocalRun (img : Array String) (limit : Nat) (input : String) (cfg : Val)
    (child : Invoke) (budget : SccLocalBudget) (id : Id) (pos : Nat) : Option (Val × Val) :=
  if id = .atom then
    sccRebaseResult input cfg token
      (ParserGroup.sccAtom img budget (realChild input cfg child) (Owner input pos cfg))
  else if id = .repeat then
    ParserGroup.checkedRepeat img child (tokenBrace img limit input budget.braceNumber budget.braceBlocks)
      budget.repeatBlocks (Owner input pos token)
  else
    sccLocalRun img limit child budget id (Owner input pos token)

abbrev TokenSchedule := Nat → Id → Nat → SccLocalBudget

/-- Execute the older bodies within one input's ranked domain. The checks
confine the invariant to canonical owners and the positions proved at the
current recursive depth. The schedule supplies only old frame budgets. -/
def tokenDispatch (img : Array String) (limit : Nat) (input : String) (cfg : Val)
    (schedule : TokenSchedule) : Nat → Invoke
  | 0, _, _ => none
  | depth+1, id, o => do
    let pos ← sccOwnerPos input token o
    guard (decide (pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1))
    tokenLocalRun img limit input cfg (tokenDispatch img limit input cfg schedule depth)
      (schedule (depth+1) id pos) id pos

theorem tokenDispatch_at {img : Array String} {limit : Nat} {input : String} {cfg : Val}
    {schedule : TokenSchedule} {depth : Nat} {id : Id} {pos : Nat}
    (inside : pos ≤ input.toList.length) (rank : sccRank input id pos ≤ depth+1) :
    tokenDispatch img limit input cfg schedule (depth+1) id (Owner input pos token) =
      tokenLocalRun img limit input cfg (tokenDispatch img limit input cfg schedule depth)
        (schedule (depth+1) id pos) id pos := by
  simp [tokenDispatch, guard, inside, rank]

theorem tokenDispatch_in {img : Array String} {limit : Nat} {input : String} {cfg o v next : Val}
    {schedule : TokenSchedule} {depth : Nat} {id : Id}
    (called : tokenDispatch img limit input cfg schedule (depth+1) id o = some (v,next)) :
    ∃ pos, o = Owner input pos token ∧ pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1 ∧
      tokenLocalRun img limit input cfg (tokenDispatch img limit input cfg schedule depth)
        (schedule (depth+1) id pos) id pos = some (v,next) := by
  obtain ⟨pos,h,called⟩ := Option.bind_eq_some_iff.mp called
  have shape := sccOwnerPos_some.mp h
  by_cases allowed : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1
  · exact ⟨pos,shape,allowed.1,allowed.2,by simpa [guard,allowed] using called⟩
  · simp [guard,allowed] at called

theorem tokenDispatch_scheduleEq {img : Array String} {limit : Nat} {input : String} {cfg : Val}
    {a b : TokenSchedule} {depth : Nat}
    (agree : ∀ level, level ≤ depth → ∀ id pos, a level id pos = b level id pos) :
    tokenDispatch img limit input cfg a depth = tokenDispatch img limit input cfg b depth := by
  induction depth with
  | zero => rfl
  | succ old ih =>
    have child := ih (fun k le => agree k (by omega))
    funext id o
    simp only [tokenDispatch, child, agree (old+1) le_rfl]

end RegexRel.OneReader.Relocate
