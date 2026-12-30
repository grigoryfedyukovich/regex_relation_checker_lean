import RegexRel.OneReader.GroupSccRepeatBlocks
import RegexRel.OneReader.GroupSccRepeatWorldFacts
namespace RegexRel.OneReader.ParserGroup
macro "rqFast" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,
      braceTransfer,repeatTry,service,transfer,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      Cursor.result,Cursor.entry,ParserGroupCode.charCast,expr,span,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)
end RegexRel.OneReader.ParserGroup
