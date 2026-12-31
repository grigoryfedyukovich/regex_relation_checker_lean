import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.GroupSccServices
import RegexRel.OneReader.ParserGroupRepeatPlain

/-! Symbolic paths of the pinned concat body for zero and one piece.
The cursor calls are explicit premises; no replacement for parse_repeat
or any of the concat body's assignments, switches, constructors or drops. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def concatBb0 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem concatAt0 : code54411[0]? = some concatBb0 := rfl
private def concatBb1 : Code := { body := [], last := End.call (⟨4, []⟩) "Vec::<Expr>::new" [] 2 }
private theorem concatAt1 : code54411[1]? = some concatBb1 := rfl
private def concatBb2 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 3 }
private theorem concatAt2 : code54411[2]? = some concatBb2 := rfl
private def concatBb3 : Code := { body := [((⟨6, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨5, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨6, []⟩)]              4 }
private theorem concatAt3 : code54411[3]? = some concatBb3 := rfl
private def concatBb4 : Code := { body := [((⟨7, []⟩), Rhs.disc (⟨5, []⟩))],    last := End.switch              (Arg.at (⟨7, []⟩))              [(1, 5), (0, 16)]              (some 12) }
private theorem concatAt4 : code54411[4]? = some concatBb4 := rfl
private def concatBb5 : Code := { body := [((⟨8, []⟩),              Rhs.use                (Arg.at                  (⟨5, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨8, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(41, 7), (124, 7)]              (some 6) }
private theorem concatAt5 : code54411[5]? = some concatBb5 := rfl
private def concatBb6 : Code := { body := [((⟨9, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 8 }
private theorem concatAt6 : code54411[6]? = some concatBb6 := rfl
private def concatBb7 : Code := { body := [((⟨9, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 8 }
private theorem concatAt7 : code54411[7]? = some concatBb7 := rfl
private def concatBb8 : Code := { body := [],    last := End.switch (Arg.at (⟨9, []⟩)) [(0, 9)] (some 16) }
private theorem concatAt8 : code54411[8]? = some concatBb8 := rfl
private def concatBb9 : Code := { body := [((⟨11, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::parse_repeat"              [Arg.at (⟨1, []⟩)]              10 }
private theorem concatAt9 : code54411[9]? = some concatBb9 := rfl
private def concatBb10 : Code := { body := [],    last := End.call              (⟨12, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨13, []⟩)]              11 }
private theorem concatAt10 : code54411[10]? = some concatBb10 := rfl
private def concatBb11 : Code := { body := [((⟨14, []⟩), Rhs.disc (⟨12, []⟩))],    last := End.switch              (Arg.at (⟨14, []⟩))              [(0, 13), (1, 14)]              (some 12) }
private theorem concatAt11 : code54411[11]? = some concatBb11 := rfl
private def concatBb13 : Code := { body := [((⟨16, []⟩),              Rhs.use                (Arg.at                  (⟨12, [Step.variant "Continue", Step.field 0]⟩)))],    last := End.call              (⟨10, []⟩)              "Vec::<Expr>::push"              [Arg.at (⟨11, []⟩),               Arg.at (⟨16, []⟩)]              3 }
private theorem concatAt13 : code54411[13]? = some concatBb13 := rfl
private def concatBb16 : Code := { body := [((⟨21, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨20, []⟩)              "<Vec<Expr> as Deref>::deref"              [Arg.at (⟨21, []⟩)]              17 }
private theorem concatAt16 : code54411[16]? = some concatBb16 := rfl
private def concatBb17 : Code := { body := [],    last := End.call              (⟨19, []⟩)              "core::slice::<impl [Expr]>::last"              [Arg.at (⟨20, []⟩)]              18 }
private theorem concatAt17 : code54411[17]? = some concatBb17 := rfl
private def concatBb18 : Code := { body := [],    last := End.call              (⟨18, []⟩)              "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>"              [Arg.at (⟨19, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:140:36: 140:42}"]              19 }
private theorem concatAt18 : code54411[18]? = some concatBb18 := rfl
private def concatBb19 : Code := { body := [],    last := End.call              (⟨17, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨18, []⟩), Arg.at (⟨2, []⟩)]              20 }
private theorem concatAt19 : code54411[19]? = some concatBb19 := rfl
private def concatBb20 : Code := { body := [((⟨23, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨22, []⟩)              "Vec::<Expr>::len"              [Arg.at (⟨23, []⟩)]              21 }
private theorem concatAt20 : code54411[20]? = some concatBb20 := rfl
private def concatBb21 : Code := { body := [],    last := End.switch              (Arg.at (⟨22, []⟩))              [(0, 24), (1, 23)]              (some 22) }
private theorem concatAt21 : code54411[21]? = some concatBb21 := rfl
private def concatBb23 : Code := { body := [((⟨29, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨28, []⟩)              "Vec::<Expr>::pop"              [Arg.at (⟨29, []⟩)]              27 }
private theorem concatAt23 : code54411[23]? = some concatBb23 := rfl
private def concatBb24 : Code := { body := [((⟨25, []⟩), Rhs.make "Empty" [])],    last := End.call              (⟨26, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨2, []⟩)]              25 }
private theorem concatAt24 : code54411[24]? = some concatBb24 := rfl
private def concatBb25 : Code := { body := [],    last := End.call              (⟨24, []⟩)              "Expr::new"              [Arg.at (⟨25, []⟩),               Arg.at (⟨26, []⟩)]              26 }
private theorem concatAt25 : code54411[25]? = some concatBb25 := rfl
private def concatBb26 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨24, []⟩)])],    last := End.goto 31 }
private theorem concatAt26 : code54411[26]? = some concatBb26 := rfl
private def concatBb27 : Code := { body := [((⟨30, []⟩), Rhs.use (Arg.str "one part"))],    last := End.call              (⟨27, []⟩)              "std::option::Option::<Expr>::expect"              [Arg.at (⟨28, []⟩),               Arg.at (⟨30, []⟩)]              28 }
private theorem concatAt27 : code54411[27]? = some concatBb27 := rfl
private def concatBb28 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨27, []⟩)])],    last := End.goto 31 }
private theorem concatAt28 : code54411[28]? = some concatBb28 := rfl
private def concatBb31 : Code := { body := [],    last := End.switch (Arg.at (⟨35, []⟩)) [(0, 32)] (some 35) }
private theorem concatAt31 : code54411[31]? = some concatBb31 := rfl
private def concatBb32 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 34 }
private theorem concatAt32 : code54411[32]? = some concatBb32 := rfl
private def concatBb34 : Code := { body := [], last := End.ret }
private theorem concatAt34 : code54411[34]? = some concatBb34 := rfl
private def concatBb35 : Code := { body := [], last := End.drop (⟨4, []⟩) 32 }
private theorem concatAt35 : code54411[35]? = some concatBb35 := rfl

macro "gsblock" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
      world,identify,transfer,serviceVecDeref,serviceLast,serviceLen,servicePop,servicePush,serviceDropVec,serviceConcatMapNone,serviceConcatMapSome,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,closingLook,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

private theorem concatDone (invoke : Invoke) (s : Store) (owner child : Val)
    (flag : s 35 = .bool true) (held : s 0 = .node "Ok" [child])
    (vec : s 4 = .node "slice" []) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54411 31 s
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = owner ∧
        t 4 = .released) := by
  gsblock concatAt31 [concatBb31,flag,held,vec,state]
  gsblock concatAt35 [concatBb35,flag,held,vec,state]
  gsblock concatAt32 [concatBb32,flag,held,vec,state]
  refine Returns.done concatAt34 rfl (by rfl) ?_
  simp [Store.set,parserOwner,held,state]

theorem concatTailEmpty (invoke : Invoke) (s : Store) (owner : Val) (start : Nat)
    (vec : s 4 = .node "slice" []) (flag : s 35 = .bool true)
    (atStart : s 2 = .nat start) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54411 16 s
      (fun t => t 0 = .node "Ok" [emptyExpr start start] ∧ t parserOwner = owner ∧
        t 4 = .released) := by
  gsblock concatAt16 [concatBb16,flag,vec,state,atStart] -- deref
  gsblock concatAt17 [concatBb17,flag,vec,state,atStart] -- last
  gsblock concatAt18 [concatBb18,optionRead,flag,vec,state,atStart]
  gsblock concatAt19 [concatBb19,flag,vec,state,atStart] -- unwrap_or
  gsblock concatAt20 [concatBb20,flag,vec,state,atStart] -- len
  gsblock concatAt21 [concatBb21,flag,vec,state,atStart] -- length zero
  gsblock concatAt24 [concatBb24,executeLeaf,fixed,code27974,inert,fresh,flag,vec,state,atStart] -- Span::new
  gsblock concatAt25 [concatBb25,executeLeaf,fixed,code28317,inert,fresh,flag,vec,state,atStart] -- Expr::new
  gsblock concatAt26 [concatBb26,flag,vec,state,atStart] -- Ok
  apply concatDone
  all_goals simp [Store.set,flag,vec,state,atStart,emptyExpr,expr,span]

theorem concatTailSingle (invoke : Invoke) (s : Store) (owner kind : Val)
    (start lo hi : Nat) (vec : s 4 = .node "slice" [expr kind lo hi])
    (flag : s 35 = .bool true) (atStart : s 2 = .nat start) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54411 16 s
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = owner ∧
        t 4 = .released) := by
  gsblock concatAt16 [concatBb16,flag,vec,state,atStart]
  gsblock concatAt17 [concatBb17,flag,vec,state,atStart]
  have readLast : readRef (((s.set 21 (.ref 4 [])).set 20 (.ref 4 [])).set 19 (.node "Some" [.ref 4 [0]])) (.ref 4 [0]) =
      some (expr kind lo hi) := by simp [readRef,sub,Store.set,vec]
  have mapped := serviceConcatMapSome _ _ _ _ _ readLast
  gsblock concatAt18 [concatBb18,layoutName,ty,expr,span,flag,vec,state,atStart,mapped]
  gsblock concatAt19 [concatBb19,flag,vec,state,atStart]
  gsblock concatAt20 [concatBb20,flag,vec,state,atStart]
  gsblock concatAt21 [concatBb21,flag,vec,state,atStart]
  gsblock concatAt23 [concatBb23,flag,vec,state,atStart]
  gsblock concatAt27 [concatBb27,flag,vec,state,atStart]
  gsblock concatAt28 [concatBb28,flag,vec,state,atStart]
  apply concatDone
  all_goals simp [Store.set,flag,vec,state,expr,span]

/-- A stopped concat loop goes through the real lookahead switch before
entering the constructor/take-one tail, whether EOF or a group close. -/
private theorem concatStop (invoke : Invoke) (s : Store) (owner : Val)
    (close : Option Nat) (P : Store → Prop)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (peeked : invoke .peek owner = some (closingLook close,owner))
    (tail : ∀ t : Store, t 4 = s 4 → t 35 = s 35 → t 2 = s 2 → t 100 = owner →
      Returns (world fixed {} invoke) code54411 16 t P) :
    Returns (world fixed {} invoke) code54411 3 s P := by
  change s 1 = .ref 100 [] at self
  gsblock concatAt3 [concatBb3,self,state,peeked]
  cases close with
  | none =>
    gsblock concatAt4 [concatBb4,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]
  | some offset =>
    gsblock concatAt4 [concatBb4,self,state,peeked]
    gsblock concatAt5 [concatBb5,self,state,peeked]
    gsblock concatAt7 [concatBb7,self,state,peeked]
    gsblock concatAt8 [concatBb8,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]

/-- Empty concat, from entry, for any parser owner with EOF/close lookahead. -/
theorem concatEmpty (invoke : Invoke) (owner : Val) (start : Nat)
    (close : Option Nat)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (peeked : invoke .peek owner = some (closingLook close,owner)) :
    Returns (world fixed {} invoke) code54411 0 (frame owner)
      (fun t => t 0 = .node "Ok" [emptyExpr start start] ∧ t parserOwner = owner ∧
        t 4 = .released) := by
  gsblock concatAt0 [concatBb0,offsetCall,peeked]
  gsblock concatAt1 [concatBb1,offsetCall,peeked]
  gsblock concatAt2 [concatBb2,offsetCall,peeked]
  apply concatStop invoke _ owner close
  · rfl
  · rfl
  · exact peeked
  · intro t vec flag startAt state
    apply concatTailEmpty invoke t owner start
    all_goals simp [Store.set,frame,parserOwner] at *
    all_goals assumption

/-- Single-piece concat. The only accepted initial character in this
theorem is an open parenthesis; the repeat body itself is supplied by its
separate return proof. All loop, vector, closure and drop steps still run. -/
theorem concatSingle (invoke : Invoke) (owner next kind : Val)
    (start lo hi : Nat) (close : Option Nat)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat lo,.char '(']],owner))
    (repeated : invoke .repeat owner = some (.node "Ok" [expr kind lo hi],next))
    (stopped : invoke .peek next = some (closingLook close,next)) :
    Returns (world fixed {} invoke) code54411 0 (frame owner)
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = next ∧
        t 4 = .released) := by
  gsblock concatAt0 [concatBb0,offsetCall,peeked,repeated,stopped]
  gsblock concatAt1 [concatBb1,offsetCall,peeked,repeated,stopped]
  gsblock concatAt2 [concatBb2,offsetCall,peeked,repeated,stopped]
  gsblock concatAt3 [concatBb3,offsetCall,peeked,repeated,stopped]
  gsblock concatAt4 [concatBb4,offsetCall,peeked,repeated,stopped]
  gsblock concatAt5 [concatBb5,offsetCall,peeked,repeated,stopped]
  gsblock concatAt6 [concatBb6,offsetCall,peeked,repeated,stopped]
  gsblock concatAt8 [concatBb8,offsetCall,peeked,repeated,stopped]
  gsblock concatAt9 [concatBb9,offsetCall,peeked,repeated,stopped]
  gsblock concatAt10 [concatBb10,offsetCall,peeked,repeated,stopped]
  gsblock concatAt11 [concatBb11,offsetCall,peeked,repeated,stopped]
  gsblock concatAt13 [concatBb13,expr,span,offsetCall,peeked,repeated,stopped]
  apply concatStop invoke _ next close
  · rfl
  · rfl
  · exact stopped
  · intro t vec flag startAt state
    apply concatTailSingle invoke t next kind start lo hi
    all_goals simp [Store.set,frame,parserOwner,expr,span] at *
    all_goals assumption

end RegexRel.OneReader.ParserGroup
