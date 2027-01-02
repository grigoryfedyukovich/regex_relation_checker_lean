import RegexRel.OneReader.RelationCliCode
import RegexRel.OneReader.RelationCliMetadata
import RegexRel.OneReader.RelationDispatchPublic
import RegexRel.OneReader.MatchWorkerBoundaryRun

/-! The real CLI run's relation-command branch at bb67. Owned String
arguments are read through their actual places. The call enters the pinned
core body with its live Config and freshly named, disjoint oriented receiver
and underlying ZST; no worker or Report result is supplied. -/
namespace RegexRel.OneReader.RelationCliDispatch
open RelationCli (runnerBody runnerCode)
open RelationDispatch
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (binaryBody emptyBody binaryCode emptyCode)
open MatchWorkerBoundary (runUntil)
open RelationCliMetadata (orientedOwner traitOK freeNone)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

inductive Command where
  | empty (pattern : String)
  | binary (q : ProductQuery) (left right : String)

def Command.packet : Command → Val
  | .empty p => .node "Empty" [.str p]
  | .binary .overlap l r => .node "Overlap" [.str l,.str r]
  | .binary .inclusion l r => .node "Includes" [.str l,.str r]
  | .binary .equivalence l r => .node "Equivalent" [.str l,.str r]

/-- Every preceding field is retained: these are not default settings. -/
structure CliFields where
  f0 : Val
  f1 : Val
  f2 : Val
  f3 : Val
  f4 : Val
  f5 : Val
  f6 : Val
  f7 : Val
  f8 : Val
  f9 : Val
  f10 : Val
  f11 : Val
  f12 : Val
  f13 : Val
  f14 : Val
  f15 : Val
  f16 : Val

def CliFields.packet (x : CliFields) (cmd : Val) : Val :=
  .node "Cli" [x.f0,x.f1,x.f2,x.f3,x.f4,x.f5,x.f6,x.f7,x.f8,x.f9,x.f10,x.f11,
    x.f12,x.f13,x.f14,x.f15,x.f16,.node "Some" [cmd]]

def at67 (s : Store) (x : CliFields) (cmd : Command) (cfg owner : Val) : Store :=
  (((s.set 1 (x.packet cmd.packet)).set 47 (.ref 1 [17,0])).set 2 cfg).set 94 owner

def cliReceiver : Val := .dynRef "regexrel::RelationBackend" 94 []
def cliTag : String → Nat
  | "Empty" => 0
  | "Match" => 1
  | "Overlap" => 2
  | "Includes" => 3
  | "Equivalent" => 4
  | "Config" => 5
  | "Version" => 6
  | _ => 7

/-- A fresh callee region carries the tested live zero-sized backend.
Its two freshly numbered places are disjoint from the core locals. -/
def orientedSeed (s : Store) : Store :=
  (s.set 995 (orientedOwner (.dynRef "analysis::RelationBackend" 996 []))).set 996 backendValue

def admitOwner (s : Store) (r : Val) : Bool :=
  match receiver s r with
  | some (some "regexrel::RelationBackend",.node "OrientedBackend" [inner,.node "Forward" [],cell]) =>
    ValueEquality.same cell freeNone && traitOK (receiver s inner)
  | _ => false

def invokeCore (img : Array String) (core : World) (fuel : Nat) (s : Store) (r : Val)
    (query : Option Val) (first : String) (second : Option String) (cfg : Val) :
    Option (Val × Store) := do
  guard (admitOwner s r)
  let seed := orientedSeed s
  let child ← match query,second with
    | none,none => do
      guard (emptyBody.check img)
      let code ← compile emptyBody.capture.text
      run core code fuel 0 (emptyRawInitial seed (.str first) cfg backendReceiver)
    | some q,some rhs => do
      guard (binaryBody.check img)
      let code ← compile binaryBody.capture.text
      run core code fuel 0 (binaryRawInitial seed q (.str first) (.str rhs) cfg backendReceiver)
    | _,_ => none
  return (child 0,passBack s child)

/-- On this boundary all other commands and services are refused. -/
def world (img : Array String) (core : World) (fuel : Nat) : World where
  tagNumber := cliTag
  const _ := none
  call name args s :=
    match name,args with
    | "<std::string::String as Deref>::deref",[p] => do
      let (none,.str text) ← receiver s p | none
      return (.str text,s)
    | "analyze_empty_with_backend",[.str p,.ref 2 [],r] =>
      invokeCore img core fuel s r none p none (s 2)
    | "analyze_binary_with_backend",[q,.str l,.str r,.ref 2 [],b] =>
      invokeCore img core fuel s b (some q) l (some r) (s 2)
    | _,_ => none

def dispatch (cli img : Array String) (core : World) (fuel : Nat) (s : Store) :
    Option Store := do
  guard (runnerBody.check cli)
  let code ← compile runnerBody.capture.text
  runUntil (world img core fuel) code 83 4 67 s

theorem dispatch_gate {cli img core fuel s} (bad : runnerBody.check cli = false) :
    dispatch cli img core fuel s = none := by simp [dispatch,guard,bad]

theorem dispatch_checked {cli img core fuel s} (good : runnerBody.check cli = true) :
    dispatch cli img core fuel s = runUntil (world img core fuel) runnerCode 83 4 67 s := by
  simp [dispatch,guard,good,ReportHelpers.CheckedBody.compiled good]
  rfl

def after67 (s : Store) (cmd : Command) : Store :=
  let tag := match cmd with
    | .empty _ => 0
    | .binary .overlap _ _ => 2
    | .binary .inclusion _ _ => 3
    | .binary .equivalence _ _ => 4
  ((s.set 98 (.ref 94 [])).set 97 cliReceiver).set 103 (.nat tag)

theorem switch_exact (img : Array String) (core : World) (fuel : Nat) (s : Store)
    (x : CliFields) (cmd : Command) (cfg inner : Val) :
    advance (world img core fuel) runnerCode[67] (at67 s x cmd cfg (orientedOwner inner)) =
    some ((match cmd with
      | .empty _ => 73
      | .binary .overlap _ _ => 71
      | .binary .inclusion _ _ => 70
      | .binary .equivalence _ _ => 69),
      after67 (at67 s x cmd cfg (orientedOwner inner)) cmd) := by
  cases cmd with
  | empty => rfl
  | binary q => cases q <;> rfl

/-- Stores immediately before the nested core call, including both original
String-place loans. No argument is read from a precomputed query answer. -/
def beforeCall (s : Store) (cmd : Command) : Store :=
  let t := after67 s cmd
  match cmd with
  | .empty p => ((t.set 104 (.ref 1 [17,0,0])).set 105 (.str p)).set 106 (.ref 2 [])
  | .binary .overlap l r =>
    (((((t.set 112 (.ref 1 [17,0,0])).set 113 (.ref 1 [17,0,1])).set 114 (.node "Overlap" [])).set 115 (.str l)).set 116 (.str r)).set 117 (.ref 2 [])
  | .binary .inclusion l r =>
    (((((t.set 118 (.ref 1 [17,0,0])).set 119 (.ref 1 [17,0,1])).set 120 (.node "Includes" [])).set 121 (.str l)).set 122 (.str r)).set 123 (.ref 2 [])
  | .binary .equivalence l r =>
    (((((t.set 124 (.ref 1 [17,0,0])).set 125 (.ref 1 [17,0,1])).set 126 (.node "Equivalent" [])).set 127 (.str l)).set 128 (.str r)).set 129 (.ref 2 [])

def expected (img : Array String) (core : World) (fuel : Nat) (s : Store)
    (cmd : Command) (cfg : Val) : Option Store :=
  let t := beforeCall s cmd
  (match cmd with
   | .empty p => invokeCore img core fuel t cliReceiver none p none cfg
   | .binary q l r => invokeCore img core fuel t cliReceiver (some (RelationValidator.queryValue q)) l (some r) cfg).map
    (fun (ans : Val × Store) => ans.2.set 102 ans.1)

end RegexRel.OneReader.RelationCliDispatch
