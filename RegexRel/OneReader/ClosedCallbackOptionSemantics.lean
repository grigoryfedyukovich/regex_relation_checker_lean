import RegexRel.OneReader.ClosedCallbackLeafSemantics
import RegexRel.OneReader.Cursor
import RegexRel.OneReader.FrontendErrors

namespace RegexRel.OneReader.ClosedCallbacks

theorem mapSome_answer (invoke : Nat → Invoke) (id : Nat) (child : String) (s : Store)
    (value closure : Val) :
    (combinatorProgram id child .map s (someVal value) closure).answer invoke =
      (invoke id child [closure,value] s).map (fun (v,t) => (someVal v,t)) := by
  rw [Protocol.answer, show combinatorProgram id child .map s (someVal value) closure =
    Protocol.once id child [closure,value] s someVal from rfl, Protocol.once_run]
  cases invoke id child [closure,value] s <;> rfl

theorem andThenSome_answer (invoke : Nat → Invoke) (id : Nat) (child : String) (s : Store)
    (value closure : Val) :
    (combinatorProgram id child .andThen s (someVal value) closure).answer invoke =
      invoke id child [closure,value] s := by
  rw [Protocol.answer, show combinatorProgram id child .andThen s (someVal value) closure =
    Protocol.once id child [closure,value] s (fun x => x) from rfl, Protocol.once_run]
  cases h : invoke id child [closure,value] s with
  | none => rfl
  | some result => cases result; rfl

theorem okOrElseNone_answer (invoke : Nat → Invoke) (id : Nat) (child : String) (s : Store)
    (closure : Val) :
    (combinatorProgram id child .okOrElse s noneVal closure).answer invoke =
      (invoke id child [closure] s).map (fun (v,t) => (.node "Err" [v],t)) := by
  rw [Protocol.answer, show combinatorProgram id child .okOrElse s noneVal closure =
    Protocol.once id child [closure] s (fun v => .node "Err" [v]) from rfl, Protocol.once_run]
  cases invoke id child [closure] s <;> rfl

theorem mapErr_answer (invoke : Nat → Invoke) (id : Nat) (child : String) (s : Store)
    (err closure : Val) :
    (combinatorProgram id child .mapErr s (.node "Err" [err]) closure).answer invoke =
      (invoke id child [closure,err] s).map (fun (v,t) => (.node "Err" [v],t)) := by
  rw [Protocol.answer, show combinatorProgram id child .mapErr s (.node "Err" [err]) closure =
    Protocol.once id child [closure,err] s (fun v => .node "Err" [v]) from rfl, Protocol.once_run]
  cases invoke id child [closure,err] s <;> rfl

theorem defaultHint_world (invoke : Nat → Invoke) (id : Nat) (s : Store)
    (err : Val) (img : Array String)
    (child : invoke id defaultHintName [.node "FrontendError::with_default_hint" [],err] s =
      (FrontendErrors.withDefault img err).map (fun (out,dropped) => (out,s.set 90 dropped))) :
    (combinatorProgram id defaultHintName .mapErr s (.node "Err" [err])
      (.node "FrontendError::with_default_hint" [])).answer invoke =
      (FrontendErrors.withDefault img err).map (fun (out,dropped) => (.node "Err" [out],s.set 90 dropped)) := by
  rw [mapErr_answer, child]
  cases FrontendErrors.withDefault img err <;> rfl

theorem cursorMap_world (invoke : Nat → Invoke) (id : Nat) (s : Store) (entry closure : Val)
    (img : Array String)
    (child : invoke id (parserClosure "current_offset") [closure,entry] s =
      (Cursor.mapper Cursor.closCode entry).map (·,s)) :
    (combinatorProgram id (parserClosure "current_offset") .map s (someVal entry) closure).answer invoke =
      (Cursor.world img Cursor.closCode).call
        "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>"
        [someVal entry,closure] s := by
  rw [mapSome_answer, child]
  cases observed : Cursor.mapper Cursor.closCode entry <;> simp [Cursor.world,someVal,observed]

end RegexRel.OneReader.ClosedCallbacks
