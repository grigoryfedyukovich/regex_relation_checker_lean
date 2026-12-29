import RegexRel.OneReader.ClosedCallbackProtocol

namespace RegexRel.OneReader.ClosedCallbacks

inductive Combinator where
  | map
  | andThen
  | okOrElse
  | mapErr
  deriving DecidableEq, Repr

def parserClosure (body : String) (index : Nat := 0) : String :=
  "parser::<impl at src/parser.rs:84:1: 84:20>::" ++ body ++ "::{closure#" ++ toString index ++ "}"

def defaultHintName := "FrontendError::with_default_hint"
def witnessClosureName := "report_from_match_outcome::{closure#0}"
def repeatClosureName := "count_states::{closure#0}"
def overheadClosureName := "count_states::{closure#1}"

/-- Each monomorphized name specifies both the Rust combinator and the
pinned first-party target. The closure value is still taken from the
actual call arguments. -/
def combinators : List (String × Combinator × String) := [
  ("Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>", .mapErr, defaultHintName),
  ("Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>", .mapErr, defaultHintName),
  ("std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>", .map, parserClosure "parse_escape"),
  ("std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>", .map, parserClosure "parse_alt"),
  ("std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>", .map, parserClosure "parse_concat"),
  ("std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>", .map, parserClosure "current_offset"),
  ("std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>", .okOrElse, parserClosure "parse_braced_quantifier" 1),
  ("std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>", .okOrElse, parserClosure "parse_atom"),
  ("std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>", .okOrElse, parserClosure "parse_class_atom"),
  ("std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>", .map, witnessClosureName),
  ("std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>", .andThen, repeatClosureName),
  ("std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>", .andThen, overheadClosureName),
  ("std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>", .andThen, parserClosure "parse_number"),
  ("std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>", .okOrElse, parserClosure "parse_braced_quantifier"),
  ("std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>", .okOrElse, parserClosure "parse_number" 1)]

def combinatorRule (name : String) : Option (Combinator × String) :=
  (combinators.find? (fun rule => rule.1 == name)).map Prod.snd

def Protocol.once (id : Nat) (child : String) (args : List Val) (caller : Store) (wrap : Val → Val) :
    Protocol :=
  .request id child args caller fun result after => .returnValue (wrap result) after

def combinatorProgram (id : Nat) (child : String) (kind : Combinator) (caller : Store)
    (value closure : Val) : Protocol :=
  match kind, value with
  | .map, .node "Some" [v] => Protocol.once id child [closure, v] caller (fun out => .node "Some" [out])
  | .andThen, .node "Some" [v] => Protocol.once id child [closure, v] caller (fun out => out)
  | .map, v@(.node "None" []) | .andThen, v@(.node "None" []) => .returnValue v caller
  | .okOrElse, .node "Some" [v] => .returnValue (.node "Ok" [v]) caller
  | .okOrElse, .node "None" [] => Protocol.once id child [closure] caller (fun out => .node "Err" [out])
  | .mapErr, v@(.node "Ok" [_]) => .returnValue v caller
  | .mapErr, .node "Err" [e] => Protocol.once id child [closure, e] caller (fun out => .node "Err" [out])
  | _, _ => .refuse

theorem Protocol.once_run (invoke : Nat → Invoke) (id : Nat) (child : String) (args : List Val)
    (s : Store) (wrap : Val → Val) :
    (Protocol.once id child args s wrap).run invoke =
      (invoke id child args s).map (fun (v,t) => (wrap v,t,[⟨id,child,args,s,v,t⟩])) := by
  cases h : invoke id child args s with
  | none => simp [Protocol.once, Protocol.run, h]
  | some pair =>
    obtain ⟨v,t⟩ := pair
    simp [Protocol.once, Protocol.run, h]

theorem combinatorProgram_requests (invoke : Nat → Invoke) {id child kind s value closure out t requests}
    (ran : (combinatorProgram id child kind s value closure).run invoke = some (out,t,requests)) :
    requests = [] ∨ ∃ q, requests = [q] ∧ q.context = id ∧ q.name = child ∧ q.before = s := by
  unfold combinatorProgram at ran
  split at ran
  all_goals first
    | rw [Protocol.once_run] at ran
      simp at ran
      obtain ⟨v, t', _, _, _, shape⟩ := ran
      exact .inr ⟨_, shape.symm, rfl, rfl, rfl⟩
    | simp [Protocol.run] at ran
      exact .inl ran.2.2
    | simp [Protocol.run] at ran

theorem combinatorInventory : combinators.length = 15 ∧ (combinators.map Prod.fst).Nodup := by decide

end RegexRel.OneReader.ClosedCallbacks
