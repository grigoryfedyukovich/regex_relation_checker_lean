import RegexRel.OneReader.ClassParserConcrete

/-! Foreign parser owners are rebased into the class-local Config slot
before interpretation and restored afterwards. This is an explicit
value-memory adapter so the enclosing parser need not share private
numeric store slots with the class body. -/
namespace RegexRel.OneReader.ClassParser

def invokeClass (img : Array String) (clipFuel fuel : Nat) (parser config : Val) (start : Nat) :
    Option (Val × Val) := do
  let .node "Parser" [input,entries,pos,original] := parser | none
  let (out,.node "Parser" [i,es,p,.ref root []]) ← checkedClass img clipFuel fuel
    (.node "Parser" [input,entries,pos,configRef]) config start | none
  guard (root == configSlot)
  return (out,.node "Parser" [i,es,p,original])

def invokeClassAudit (img : Array String) (clipFuel fuel : Nat) (parser config : Val) (start : Nat) :
    Option (Val × Val × Val) := do
  let .node "Parser" [input,entries,pos,original] := parser | none
  let (out,.node "Parser" [i,es,p,.ref root []],log) ← checkedClassAudit img clipFuel fuel
    (.node "Parser" [input,entries,pos,configRef]) config start | none
  guard (root == configSlot)
  return (out,.node "Parser" [i,es,p,original],log)

theorem invokeClass_exact_of_local {img : Array String} {clipFuel fuel : Nat}
    (input : String) (pos stop start : Nat) (cfg original out : Val)
    (ran : checkedClass img clipFuel fuel (ownerValue input pos) cfg start = some (out,ownerValue input stop)) :
    invokeClass img clipFuel fuel (Cursor.parser input pos original).encoded cfg start =
      some (out,(Cursor.parser input stop original).encoded) := by
  unfold invokeClass
  change (do let (out,Val.node "Parser" [i,es,p,.ref root []]) ← checkedClass img clipFuel fuel (ownerValue input pos) cfg start | none
             guard (root == configSlot)
             return (out,Val.node "Parser" [i,es,p,original])) = _
  rw [ran]
  simp [ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,configRef,guard]

end RegexRel.OneReader.ClassParser
