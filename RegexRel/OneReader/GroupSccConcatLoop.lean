import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.GroupSccServices
import RegexRel.OneReader.ParserGroupRepeatPlain

/-! General successful loop iteration, with an arbitrary previously
accumulated typed-vector prefix. This proves the actual control/data-flow
step rather than one concrete vector length. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
private def loopBb3 : Code := { body := [((⟨6, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨5, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨6, []⟩)]              4 }
private theorem loopAt3 : code54411[3]? = some loopBb3 := rfl
private def loopBb4 : Code := { body := [((⟨7, []⟩), Rhs.disc (⟨5, []⟩))],    last := End.switch              (Arg.at (⟨7, []⟩))              [(1, 5), (0, 16)]              (some 12) }
private theorem loopAt4 : code54411[4]? = some loopBb4 := rfl
private def loopBb5 : Code := { body := [((⟨8, []⟩),              Rhs.use                (Arg.at                  (⟨5, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨8, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(41, 7), (124, 7)]              (some 6) }
private theorem loopAt5 : code54411[5]? = some loopBb5 := rfl
private def loopBb6 : Code := { body := [((⟨9, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 8 }
private theorem loopAt6 : code54411[6]? = some loopBb6 := rfl
private def loopBb8 : Code := { body := [],    last := End.switch (Arg.at (⟨9, []⟩)) [(0, 9)] (some 16) }
private theorem loopAt8 : code54411[8]? = some loopBb8 := rfl
private def loopBb9 : Code := { body := [((⟨11, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::parse_repeat"              [Arg.at (⟨1, []⟩)]              10 }
private theorem loopAt9 : code54411[9]? = some loopBb9 := rfl
private def loopBb10 : Code := { body := [],    last := End.call              (⟨12, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨13, []⟩)]              11 }
private theorem loopAt10 : code54411[10]? = some loopBb10 := rfl
private def loopBb11 : Code := { body := [((⟨14, []⟩), Rhs.disc (⟨12, []⟩))],    last := End.switch              (Arg.at (⟨14, []⟩))              [(0, 13), (1, 14)]              (some 12) }
private theorem loopAt11 : code54411[11]? = some loopBb11 := rfl
private def loopBb13 : Code := { body := [((⟨16, []⟩),              Rhs.use                (Arg.at                  (⟨12, [Step.variant "Continue", Step.field 0]⟩)))],    last := End.call              (⟨10, []⟩)              "Vec::<Expr>::push"              [Arg.at (⟨11, []⟩),               Arg.at (⟨16, []⟩)]              3 }
private theorem loopAt13 : code54411[13]? = some loopBb13 := rfl

macro "concatLoopStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      world,identify,transfer,servicePush,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

/-- Execute one real concat iteration for any lookahead other than the two
delimiters. The supplied successful repeat is executed through the genuine
transfer, then branched on and pushed. The continuation sees the updated
owner, typed new vector and unchanged caller metadata. -/
theorem concatPushOne (invoke : Invoke) (s : Store) (owner next kind : Val)
    (xs : List Val) (start lo hi lookOffset : Nat) (look : Char)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" xs) (flag : s 35 = .bool true) (atStart : s 2 = .nat start)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat lookOffset,.char look]],owner))
    (notClose : 41 ≠ look.toNat) (notBar : 124 ≠ look.toNat)
    (repeated : invoke .repeat owner = some (.node "Ok" [expr kind lo hi],next))
    (P : Store → Prop)
    (rest : ∀ t : Store, t 1 = .ref parserOwner [] → t 100 = next →
      t 4 = .node "slice" (xs ++ [expr kind lo hi]) →
      t 35 = .bool true → t 2 = .nat start → Returns (world fixed {} invoke) code54411 3 t P) :
    Returns (world fixed {} invoke) code54411 3 s P := by
  change s 1 = .ref 100 [] at self
  concatLoopStep loopAt3 [loopBb3,self,state,peeked,vec,flag,atStart]
  concatLoopStep loopAt4 [loopBb4,state,peeked,vec,flag,atStart]
  concatLoopStep loopAt5 [loopBb5,state,peeked,notClose,notBar,vec,flag,atStart]
  concatLoopStep loopAt6 [loopBb6]
  concatLoopStep loopAt8 [loopBb8]
  concatLoopStep loopAt9 [loopBb9,self,state,peeked,repeated,vec,flag,atStart]
  concatLoopStep loopAt10 [loopBb10]
  concatLoopStep loopAt11 [loopBb11]
  concatLoopStep loopAt13 [loopBb13,vec,expr,span]
  apply rest
  all_goals simp [Store.set,parserOwner,self,state,vec,flag,atStart,expr,span]

end RegexRel.OneReader.ParserGroup
