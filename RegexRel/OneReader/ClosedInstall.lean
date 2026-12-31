import RegexRel.OneReader.SyncExternal
import RegexRel.OneReader.RankBudgetEntry
import RegexRel.OneReader.RankChoice
import RegexRel.OneReader.SyncSelect
import RegexRel.OneReader.ClosedTreeBorrow
import RegexRel.OneReader.RelationDispatchBodies
import RegexRel.OneReader.ClosedRouting
import RegexRel.OneReader.ClosedCallbackFrames
import RegexRel.OneReader.ClosedCallbackScope
import RegexRel.OneReader.ClosedScalarFrame

/-! Install the direct body reader and all callback programs into a
recursive machine. Names, captures, actual arguments and the live store
determine the frame. A library operation gets no hook for a direct answer. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks ClosedImage

inductive Portal where
  | membership | empty | binary

def Portal.name : Portal → String
  | .membership => "analyze_match_with_backend"
  | .empty => "analyze_empty_with_backend"
  | .binary => "analyze_binary_with_backend"

def Portal.capture : Portal → LinkedBodies.Capture
  | .membership => MatchRoute.coreCapture
  | .empty => RelationValidatorCaller.emptyCapture
  | .binary => RelationValidatorCaller.binaryCapture

def Portal.code : Portal → List Code
  | .membership => MatchRoute.coreCode
  | .empty => RelationValidatorCaller.emptyCode
  | .binary => RelationValidatorCaller.binaryCode

inductive Place where
  | entry (kind : Portal)
  | matchCore | emptyCore | binaryCore
  | budget (i : Nat)
  | size (i : Nat)
  | leaf (e : ErrorLeaf)
  | direct (name : String)
  | callback (name : String)

def entryPolicy (kind : Portal) : Policy := ⟨fun n => n == kind.name,fun _ => false,fun _ => false⟩

def Place.policy : Place → Policy
  | .entry k => entryPolicy k
  | .budget i => Budget.policy i
  | .size i => (SizeRec.sizeLayout #[]).policy i
  | .leaf _ => ⟨fun _ => false,fun _ => false,fun _ => false⟩
  | .matchCore => matchRoot
  | .emptyCore | .binaryCore => relationRoot
  | .direct _ | .callback _ => nested

/-- Only the 217 enumerated names can be supplied by the external
contract. Five of them are intercepted by wrapper dispatch. -/
structure Services where
  tag : Place → String → Nat
  constant : Place → String → Option Val
  external : Place → {n : String // n ∈ externalNames} → List Val → Store → Option (Val × Store)

def Services.world (e : Services) (c : Place) : World where
  tagNumber := e.tag c
  const := e.constant c
  call := callService (e.external c)

structure OperandPlan where
  ranks : SizeBudgets
  config : MatchRelG3RawNfa.NativeConfig
  form : ParserOuter.ConfigForm

structure Setup where
  pin : Array String
  img : Array String
  fuel : Nat
  services : Services
  operands : Option OperandPlan := none

def Setup.sizeBudgets (cfg : Setup) := cfg.operands.map OperandPlan.ranks

def initialCore (s : Store) (pat input b : Val) :=
  MatchRoute.initial s pat input (s 70) b

def passBack (outer inner : Store) : Store :=
  (((outer.set 73 (inner 73)).set 74 (inner 74)).set 94 (inner 94)).set 95 (inner 95)

def relationPass (outer inner : Store) : Store :=
  (((outer.set 990 (inner 990)).set 991 (inner 991)).set 992 (inner 992)).set 993 (inner 993)

def Portal.start (s : Store) : Portal → List Val → Option Store
  | .membership,[pat,input,.ref 70 [],b] => some (initialCore s pat input b)
  | .empty,[p,.ref 994 [],b] =>
    some ((((s.set 1 p).set 2 (.ref 994 [])).set 3 b).set 994 (s 994))
  | .binary,[q,l,r,.ref 994 [],b] =>
    some ((((((s.set 1 q).set 2 l).set 3 r).set 4 (.ref 994 [])).set 5 b).set 994 (s 994))
  | _,_ => none

def Portal.core : Portal → Place
  | .membership => .matchCore
  | .empty => .emptyCore
  | .binary => .binaryCore

def Portal.resume : Portal → Store → Store → Store
  | .membership => passBack
  | _ => relationPass

def Portal.promotion : Portal → String
  | .membership => "analysis::analyze_match::promoted[0]"
  | .empty => "analysis::analyze_empty::promoted[0]"
  | .binary => "analysis::analyze_binary::promoted[0]"

def Portal.owner : Portal → Nat
  | .membership => 71
  | _ => 995

def Setup.entryPick (cfg : Setup) (k : Portal) (n : String) (vs : List Val) (s : Store) :
    Option (Frame × Place) := do
  let initial ← k.start s vs
  if n == k.name && typedAuditGate k.capture cfg.img k.code then
    return (⟨0,k.code,cfg.fuel,0,initial,fun t => some (t 0,k.resume s t)⟩,k.core)
  else none

def Place.journalOwner : Place → Sync.Caller
  | .matchCore => .core
  | .emptyCore | .binaryCore => .relationCore
  | .direct n =>
    if n = SyncWorker.backendName then .backend
    else if n = SyncWorker.workerName then .worker else .other
  | _ => .other

def Place.root : Place → Bool
  | .matchCore | .emptyCore | .binaryCore => true
  | _ => false

def Place.relation : Place → Bool
  | .emptyCore | .binaryCore => true
  | _ => false

def Setup.standardPick (cfg : Setup) (c : Place) (n : String) (vs : List Val) (s : Store) :
    Option (Frame × Place) :=
    if isChildName n then
      (selectCallbackFrame cfg.img 0 n vs s).map (fun f => (f,.callback n))
    else if n = scalarCallName then
      match c with
      | .direct parent =>
        (selectParserScalar cfg.pin cfg.img cfg.fuel parent vs s).map (fun (f,symbol) => (f,.direct symbol))
      | _ => none
    else
      ((ClosedStack.select cfg.pin cfg.img cfg.fuel n vs s).bind
        (Sync.prepare cfg.pin cfg.img c.journalOwner n vs s)).map (fun f => (f,.direct n))

theorem Setup.standardPick_other (cfg : Setup) (c : Place) {n : String}
    (ordinary : n ≠ scalarCallName) (vs : List Val) (s : Store) :
    cfg.standardPick c n vs s =
      if isChildName n then
        (selectCallbackFrame cfg.img 0 n vs s).map (fun f => (f,.callback n))
      else
        ((ClosedStack.select cfg.pin cfg.img cfg.fuel n vs s).bind
          (Sync.prepare cfg.pin cfg.img c.journalOwner n vs s)).map (fun f => (f,.direct n)) := by
  simp [Setup.standardPick,ordinary]

def Setup.pickRoot (cfg : Setup) (c : Place) (n : String) (vs : List Val) (s : Store) :
    Option (Frame × Place) :=
  if n = ErrorLeaf.kind.name then
    (ErrorLeaf.select cfg.img c.relation vs s .kind).map (fun f => (f,.leaf .kind))
  else if n = ErrorLeaf.into.name then
    (ErrorLeaf.select cfg.img c.relation vs s .into).map (fun f => (f,.leaf .into))
  else if n = Budget.name then
    match cfg.operands with
    | some plan =>
      (Budget.select cfg.img plan.config plan.form c.relation vs s).map fun f => (f,.budget 2)
    | none => cfg.standardPick c n vs s
  else if n = Ranked.sizeName then
    match cfg.sizeBudgets with
    | some ranks =>
      if Ranked.gate cfg.img then
        (Ranked.selectSize cfg.img ranks vs s).map fun (rank,f) => (f,.size (rank+1))
      else none
    | none => cfg.standardPick c n vs s
  else cfg.standardPick c n vs s

def Setup.pick (cfg : Setup) (c : Place) (n : String) (vs : List Val) (s : Store) :
    Option (Frame × Place) :=
  match c with
  | .entry k => cfg.entryPick k n vs s
  | .leaf _ => none
  | .budget i => (Budget.layout cfg.img).attach Place.budget i n vs s
  | .size i => (SizeRec.sizeLayout cfg.img).attach Place.size i n vs s
  | _ => if c.root then cfg.pickRoot c n vs s else cfg.standardPick c n vs s

def Setup.base (cfg : Setup) : Place → World
  | .entry k => ⟨fun _ => 0,
      fun n => if n = k.promotion then some (.ref k.owner []) else none,
      fun _ _ _ => none⟩
  | .budget i => (Budget.layout cfg.img).base i
  | .size i => (SizeRec.sizeLayout cfg.img).base i
  | .leaf e => e.service
  | .callback n => (callbackWorldSeed cfg.img n).getD inertWorld
  | .direct n => (scalarBaseWorld cfg.img n).getD
      (Sync.directWorld n {cfg.services.world (.direct n) with
        const := staticConstant n (cfg.services.constant (.direct n))})
  | c => cfg.services.world c

theorem Setup.base_direct_other (cfg : Setup) {n : String}
    (ascii : n ≠ scalarSymbol .ascii) (unicode : n ≠ scalarSymbol .unicode) :
    cfg.base (.direct n) = Sync.directWorld n {cfg.services.world (.direct n) with
      const := staticConstant n (cfg.services.constant (.direct n))} := by
  simp [Setup.base,scalar_base_other cfg.img ascii unicode]

def Setup.machine (cfg : Setup) : Machine Place where
  base := cfg.base
  policy := Place.policy
  pick := cfg.pick
  library
    | .budget i => (Budget.layout cfg.img).programAt i
    | .size i => (SizeRec.sizeLayout cfg.img).programAt i
    | _ => fun n args => program pinnedScalarFormat 0 n (normalizeSeeds n args)

theorem Setup.budgetEmbedded (cfg : Setup) :
    Embedded (Budget.layout cfg.img) cfg.machine Place.budget :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Setup.budget_eval (cfg : Setup) (d : Nat) (enough : 2 ≤ d) :
    cfg.machine.eval d (.budget 2) = (Budget.layout cfg.img).world 2 :=
  cfg.budgetEmbedded.eval d 2 enough

theorem Setup.embedded (cfg : Setup) :
    Embedded (SizeRec.sizeLayout cfg.img) cfg.machine Place.size :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Setup.size_eval (cfg : Setup) (d i : Nat) (enough : i ≤ d) :
    cfg.machine.eval d (.size i) = (SizeRec.sizeLayout cfg.img).world i :=
  cfg.embedded.eval d i enough

theorem Setup.leaf_eval (cfg : Setup) (d : Nat) (e : ErrorLeaf) :
    cfg.machine.eval d (.leaf e) = e.service := by
  cases d <;> cases e <;> rfl

theorem Setup.admits_requests {invoke n vs s out t qs}
    (ran : dispatch pinnedScalarFormat 0 invoke n vs s = some (out,t,qs)) :
    ((program pinnedScalarFormat 0 n vs s).scope 0 nested.child).run (fun _ => invoke) =
      some (out,t,qs) :=
  dispatch_admitted ran (fun _ child => child_accepted child)

end RegexRel.OneReader.ClosedRegistry
