import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.GroupSccServices

/-! One arbitrary successful iteration of the real alternative loop.
The bar is observed and actually bumped; the next branch comes from an
actual concat transfer, and the vector push and backedge are executed. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
private def barBb10 : Code := { body := [((⟨14, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨14, []⟩)]              11 }
private theorem barAt10 : code54102[10]? = some barBb10 := rfl
private def barBb11 : Code := { body := [((⟨15, []⟩), Rhs.disc (⟨13, []⟩))],    last := End.switch              (Arg.at (⟨15, []⟩))              [(1, 13), (0, 12)]              (some 5) }
private theorem barAt11 : code54102[11]? = some barBb11 := rfl
private def barBb13 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨13, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(124, 14)]              (some 12) }
private theorem barAt13 : code54102[13]? = some barBb13 := rfl
private def barBb14 : Code := { body := [((⟨12, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 15 }
private theorem barAt14 : code54102[14]? = some barBb14 := rfl
private def barBb15 : Code := { body := [],    last := End.switch (Arg.at (⟨12, []⟩)) [(0, 23)] (some 16) }
private theorem barAt15 : code54102[15]? = some barBb15 := rfl
private def barBb16 : Code := { body := [],    last := End.call              (⟨16, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              17 }
private theorem barAt16 : code54102[16]? = some barBb16 := rfl
private def barBb17 : Code := { body := [((⟨18, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨20, []⟩)              "Parser::<'_>::parse_concat"              [Arg.at (⟨1, []⟩)]              18 }
private theorem barAt17 : code54102[17]? = some barBb17 := rfl
private def barBb18 : Code := { body := [],    last := End.call              (⟨19, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨20, []⟩)]              19 }
private theorem barAt18 : code54102[18]? = some barBb18 := rfl
private def barBb19 : Code := { body := [((⟨21, []⟩), Rhs.disc (⟨19, []⟩))],    last := End.switch              (Arg.at (⟨21, []⟩))              [(0, 20), (1, 21)]              (some 5) }
private theorem barAt19 : code54102[19]? = some barBb19 := rfl
private def barBb20 : Code := { body := [((⟨23, []⟩),              Rhs.use                (Arg.at                  (⟨19, [Step.variant "Continue", Step.field 0]⟩)))],    last := End.call              (⟨17, []⟩)              "Vec::<Expr>::push"              [Arg.at (⟨18, []⟩),               Arg.at (⟨23, []⟩)]              10 }
private theorem barAt20 : code54102[20]? = some barBb20 := rfl

macro "barStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      world,identify,transfer,servicePush,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

theorem altPushOne (invoke : Invoke) (s : Store) (owner next final kind : Val)
    (xs : List Val) (start lo hi barOffset : Nat)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" xs) (flag : s 40 = .bool true) (atStart : s 2 = .nat start)
    (mem : s 101 = .released)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat barOffset,.char '|']],owner))
    (bumped : invoke .bump owner = some (.node "Some" [.node "" [.nat barOffset,.char '|']],next))
    (concatenated : invoke .concat next = some (.node "Ok" [expr kind lo hi],final))
    (P : Store → Prop)
    (rest : ∀ t : Store, t 1 = .ref parserOwner [] → t 100 = final →
      t 4 = .node "slice" (xs ++ [expr kind lo hi]) →
      t 40 = .bool true → t 2 = .nat start → t 101 = .released →
      Returns (world fixed {} invoke) code54102 10 t P) :
    Returns (world fixed {} invoke) code54102 10 s P := by
  change s 1 = .ref 100 [] at self
  barStep barAt10 [barBb10,self,state,peeked,vec,flag,atStart,mem]
  barStep barAt11 [barBb11]
  barStep barAt13 [barBb13]
  barStep barAt14 [barBb14]
  barStep barAt15 [barBb15]
  barStep barAt16 [barBb16,self,state,bumped]
  barStep barAt17 [barBb17,self,concatenated,vec,flag,atStart,mem]
  barStep barAt18 [barBb18]
  barStep barAt19 [barBb19]
  barStep barAt20 [barBb20,vec,expr,span]
  apply rest
  all_goals simp [Store.set,parserOwner,self,state,vec,flag,atStart,mem,expr,span]

end RegexRel.OneReader.ParserGroup
