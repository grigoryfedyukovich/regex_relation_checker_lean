import RegexRel.OneReader.ClosedSelected
import RegexRel.OneReader.ClosedPolicy

/-! Pinned public entry and core jobs. The seed is the caller state
before parameters and the promoted backend receiver are installed. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

inductive Command where
  | membership (pattern input : String)
  | empty (pattern : String)
  | overlap (left right : String)
  | inclusion (left right : String)
  | equivalence (left right : String)

def Command.portal : Command → Portal
  | .membership .. => .membership
  | .empty .. => .empty
  | _ => .binary

def Portal.publicCode : Portal → List Code
  | .membership => MatchRoute.entryCode
  | .empty => RelationDispatch.emptyPublicCode
  | .binary => RelationDispatch.binaryPublicCode

def Portal.publicCapture : Portal → LinkedBodies.Capture
  | .membership => MatchRoute.entryCapture
  | .empty => RelationDispatch.emptyPublicCapture
  | .binary => RelationDispatch.binaryPublicCapture

def Portal.promoted (img : Array String) : Portal → Bool
  | .membership => Promotions.check img #[] .matchBackend
  | .empty => Promotions.check img #[] .emptyBackend
  | .binary => Promotions.check img #[] .binaryBackend

def Portal.checked (img : Array String) (k : Portal) :=
  k.promoted img && typedAuditGate k.publicCapture img k.publicCode &&
    typedAuditGate k.capture img k.code

def Portal.receiver (k : Portal) : Val := .dynRef "analysis::RelationBackend" k.owner []

def backend : Val := .node "AutomataBackend" []

def binaryStart (s : Store) (config : Val) (q l r : String) :=
  (((((s.set 1 (.node q [])).set 2 (.str l)).set 3 (.str r)).set 4 (.ref 994 [])).set 994 config).set 995 backend

def Command.start (s : Store) (config : Val) : Command → Store
  | .membership p input =>
    ((((s.set 1 (.str p)).set 2 (.str input)).set 3 (.ref 70 [])).set 70 config).set 71 backend
  | .empty p => (((s.set 1 (.str p)).set 2 (.ref 994 [])).set 994 config).set 995 backend
  | .overlap l r => binaryStart s config "Overlap" l r
  | .inclusion l r => binaryStart s config "Includes" l r
  | .equivalence l r => binaryStart s config "Equivalent" l r

def binaryArgs (q l r : String) : List Val :=
  [.node q [],.str l,.str r,.ref 994 [],Portal.binary.receiver]

def Command.args : Command → List Val
  | .membership p input => [.str p,.str input,.ref 70 [],Portal.membership.receiver]
  | .empty p => [.str p,.ref 994 [],Portal.empty.receiver]
  | .overlap l r => binaryArgs "Overlap" l r
  | .inclusion l r => binaryArgs "Includes" l r
  | .equivalence l r => binaryArgs "Equivalent" l r

def Portal.entered (s : Store) : Portal → Store
  | .membership => (s.set 5 (.ref 71 [])).set 4 Portal.membership.receiver
  | .empty => (s.set 4 (.ref 995 [])).set 3 Portal.empty.receiver
  | .binary => (s.set 6 (.ref 995 [])).set 5 Portal.binary.receiver

def Command.entry (s : Store) (config : Val) (u : Command) : Job Place :=
  ⟨.entry u.portal,u.portal.publicCode,2,0,u.start s config⟩

def Command.caller (s : Store) (config : Val) (u : Command) := u.portal.entered (u.start s config)

def Command.coreInput (s : Store) (config : Val) (u : Command) : Store :=
  (u.portal.start (u.caller s config) u.args).getD (u.caller s config)

theorem Command.start_exact (s : Store) (config : Val) (u : Command) :
    u.portal.start (u.caller s config) u.args = some (u.coreInput s config) := by
  cases u <;> rfl

def Command.core (cfg : Setup) (s : Store) (config : Val) (u : Command) : Job Place :=
  ⟨u.portal.core,u.portal.code,cfg.fuel,0,u.coreInput s config⟩

def Command.returned (s : Store) (config : Val) (u : Command) (inner : Store) :=
  (u.portal.resume (u.caller s config) inner).set 0 (inner 0)

def Setup.execute (cfg : Setup) (depth : Nat) (j : Job Place) :=
  run (cfg.machine.eval depth j.ctx) j.code j.fuel j.pc j.initial

theorem Setup.enter (cfg : Setup) (s : Store) (config : Val) (u : Command)
    (gate : u.portal.checked cfg.img = true) (depth : Nat) :
    (cfg.machine.eval (depth+1) (.entry u.portal)).call u.portal.name u.args (u.caller s config) =
      (cfg.execute depth (u.core cfg s config)).map
        (fun out => (out 0,u.portal.resume (u.caller s config) out)) := by
  have typed := (Bool.and_eq_true_iff.mp gate).2
  rw [Machine.eval]
  simp only [machine,Place.policy,entryPolicy,Policy.outside,Policy.first,beq_self_eq_true,
    Bool.true_or,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte,Machine.invoke,
    Machine.select,Policy.child,Bool.not_false,Bool.and_true,pick,entryPick,Command.start_exact,
    typed,Option.bind_some,Bind.bind,Frame.invoke]
  change ((cfg.execute depth (u.core cfg s config)).bind
    (fun out => some (out 0,u.portal.resume (u.caller s config) out))) = _
  cases cfg.execute depth (u.core cfg s config) <;> rfl

theorem Portal.last_block (k : Portal) (w : World) (t : Store) :
    run w k.publicCode 1 1 t = some t := by cases k <;> rfl

/-- The entire two-block wrapper issues one call on the live receiver,
stores its result, and exits. -/
theorem Setup.wrapper (cfg : Setup) (s : Store) (config : Val) (u : Command) (depth : Nat) :
    let w := cfg.machine.eval (depth+1) (.entry u.portal)
    cfg.execute (depth+1) (u.entry s config) =
      (w.call u.portal.name u.args (u.caller s config)).bind
        (fun ans => some (ans.2.set 0 ans.1)) := by
  let w := cfg.machine.eval (depth+1) (.entry u.portal)
  have step : cfg.execute (depth+1) (u.entry s config) =
      (do let v ← w.call u.portal.name u.args (u.caller s config)
          let st ← store v.2 ⟨0,[]⟩ v.1
          pure (1,st)).bind (fun z => run w u.portal.publicCode 1 z.1 z.2) := by
    cases u <;> rfl
  rw [step]
  simp [Option.bind_assoc,store,locate,put,Portal.last_block,w]

theorem Setup.public_exact (cfg : Setup) (s : Store) (config : Val) (u : Command)
    (gate : u.portal.checked cfg.img = true) (depth : Nat) :
    cfg.execute (depth+1) (u.entry s config) =
      (cfg.execute depth (u.core cfg s config)).map (u.returned s config) := by
  rw [cfg.wrapper,cfg.enter s config u gate]
  cases cfg.execute depth (u.core cfg s config) <;> rfl

end RegexRel.OneReader.ClosedRegistry
