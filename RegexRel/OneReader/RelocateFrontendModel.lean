import RegexRel.OneReader.RelocateFrontend

/-! Invert successful old frontend executions at arbitrary values. The
fields that cross the boundary can themselves contain caller references.
These lemmas use the original stores and original services throughout. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory
open private FrontendErrors.l FrontendErrors.lf FrontendErrors.a FrontendErrors.af
  from RegexRel.OneReader.FrontendErrors
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

section Error
open FrontendErrors
variable {img : Array String} {msg : String} {sp v drop e kind : Val}

def errPacket (kind : Val) (msg : String) (a b : Val) : Val :=
  .node "FrontendError" [kind,.str msg,a,b,absent]

theorem construct_some :
    construct img kind msg sp = some v ↔ newCheck img = true ∧
      ∃ a b, sub sp [0] = some a ∧ sub sp [1] = some b ∧ v = errPacket kind msg a b := by
  cases ok : newCheck img
  · simp [construct,ok]
  cases x : sub sp [0] <;> cases y : sub sp [1] <;>
    simp [construct,ok,observe,frame,newCode,services,run,assignAll,Rhs.eval,
      Arg.eval,load,locate,walk,store,put,sub,FrontendErrors.l,FrontendErrors.lf,FrontendErrors.a,FrontendErrors.af,Store.set,End.next,x,y,
      Bind.bind,Option.map_eq_some_iff,errPacket,absent,eq_comm]

theorem syntaxError_some :
    syntaxError img msg sp = some v ↔ syntaxCheck img = true ∧
      construct img (.node "Syntax" []) msg sp = some v := by
  cases ok : syntaxCheck img
  · simp [syntaxError,ok]
  cases made : construct img (.node "Syntax" []) msg sp <;>
    simp [syntaxError,ok,observe,frame,syntaxCode,constructorWorld,run,assignAll,Rhs.eval,
      Arg.eval,load,locate,walk,store,put,sub,FrontendErrors.l,FrontendErrors.a,
      Store.set,End.next,made,Bind.bind]

theorem unsupported_some :
    unsupported img msg sp = some v ↔ unsupportedCheck img = true ∧
      construct img (.node "Unsupported" []) msg sp = some v := by
  cases ok : unsupportedCheck img
  · simp [unsupported,ok]
  cases made : construct img (.node "Unsupported" []) msg sp <;>
    simp [unsupported,ok,observe,frame,unsupportedCode,constructorWorld,run,assignAll,Rhs.eval,
      Arg.eval,load,locate,walk,store,put,sub,FrontendErrors.l,FrontendErrors.a,
      Store.set,End.next,made,Bind.bind]

end Error
end RegexRel.OneReader.Relocate
