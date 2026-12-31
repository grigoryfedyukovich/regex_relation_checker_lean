import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.ParserGroupRepeatPlain
import RegexRel.OneReader.GroupSccServices

/-! Exact singleton-alt path of the pinned body. Construction of the first
branch's temporary Box uses the inherited value-memory allocation contract;
the actual alignment, non-null check, write and into_vec instruction path
execute, rather than being assumed from the model. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def altBb0 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem altAt0 : code54102[0]? = some altBb0 := rfl
private def altBb1 : Code := { body := [], last := End.call (⟨6, []⟩) "Box::<[Expr; 1]>::new_uninit" [] 2 }
private theorem altAt1 : code54102[1]? = some altBb1 := rfl
private def altBb2 : Code := { body := [],    last := End.call              (⟨8, []⟩)              "Parser::<'_>::parse_concat"              [Arg.at (⟨1, []⟩)]              3 }
private theorem altAt2 : code54102[2]? = some altBb2 := rfl
private def altBb3 : Code := { body := [],    last := End.call              (⟨7, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨8, []⟩)]              4 }
private theorem altAt3 : code54102[3]? = some altBb3 := rfl
private def altBb4 : Code := { body := [((⟨9, []⟩), Rhs.disc (⟨7, []⟩))],    last := End.switch              (Arg.at (⟨9, []⟩))              [(0, 6), (1, 7)]              (some 5) }
private theorem altAt4 : code54102[4]? = some altBb4 := rfl
private def altBb6 : Code := { body := [((⟨11, []⟩),              Rhs.use                (Arg.at                  (⟨7, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨41, []⟩),              Rhs.cast                (Cast.boxDeref "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.at (⟨6, [Step.field 0]⟩))),             ((⟨42, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨43, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨42, []⟩))),             ((⟨44, []⟩),              Rhs.wordOp                "Sub"                64                (Arg.alignment "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.nat 1)),             ((⟨45, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨43, []⟩),                 Arg.at (⟨44, []⟩)]),             ((⟨46, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨45, []⟩), Arg.nat 0])],    last := End.check true (Arg.at (⟨46, []⟩)) 40 }
private theorem altAt6 : code54102[6]? = some altBb6 := rfl
private def altBb9 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 10 }
private theorem altAt9 : code54102[9]? = some altBb9 := rfl
private def altBb10 : Code := { body := [((⟨14, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨14, []⟩)]              11 }
private theorem altAt10 : code54102[10]? = some altBb10 := rfl
private def altBb11 : Code := { body := [((⟨15, []⟩), Rhs.disc (⟨13, []⟩))],    last := End.switch              (Arg.at (⟨15, []⟩))              [(1, 13), (0, 12)]              (some 5) }
private theorem altAt11 : code54102[11]? = some altBb11 := rfl
private def altBb12 : Code := { body := [((⟨12, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 15 }
private theorem altAt12 : code54102[12]? = some altBb12 := rfl
private def altBb13 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨13, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(124, 14)]              (some 12) }
private theorem altAt13 : code54102[13]? = some altBb13 := rfl
private def altBb15 : Code := { body := [],    last := End.switch (Arg.at (⟨12, []⟩)) [(0, 23)] (some 16) }
private theorem altAt15 : code54102[15]? = some altBb15 := rfl
private def altBb23 : Code := { body := [((⟨28, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨27, []⟩)              "<Vec<Expr> as Deref>::deref"              [Arg.at (⟨28, []⟩)]              24 }
private theorem altAt23 : code54102[23]? = some altBb23 := rfl
private def altBb24 : Code := { body := [],    last := End.call              (⟨26, []⟩)              "core::slice::<impl [Expr]>::last"              [Arg.at (⟨27, []⟩)]              25 }
private theorem altAt24 : code54102[24]? = some altBb24 := rfl
private def altBb25 : Code := { body := [],    last := End.call              (⟨25, []⟩)              "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>"              [Arg.at (⟨26, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:123:39: 123:45}"]              26 }
private theorem altAt25 : code54102[25]? = some altBb25 := rfl
private def altBb26 : Code := { body := [],    last := End.call              (⟨24, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨25, []⟩), Arg.at (⟨2, []⟩)]              27 }
private theorem altAt26 : code54102[26]? = some altBb26 := rfl
private def altBb27 : Code := { body := [((⟨31, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨30, []⟩)              "Vec::<Expr>::len"              [Arg.at (⟨31, []⟩)]              28 }
private theorem altAt27 : code54102[27]? = some altBb27 := rfl
private def altBb28 : Code := { body := [((⟨29, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨30, []⟩), Arg.nat 1])],    last := End.switch (Arg.at (⟨29, []⟩)) [(0, 32)] (some 29) }
private theorem altAt28 : code54102[28]? = some altBb28 := rfl
private def altBb29 : Code := { body := [((⟨34, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨33, []⟩)              "Vec::<Expr>::pop"              [Arg.at (⟨34, []⟩)]              30 }
private theorem altAt29 : code54102[29]? = some altBb29 := rfl
private def altBb30 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.str "one branch"))],    last := End.call              (⟨32, []⟩)              "std::option::Option::<Expr>::expect"              [Arg.at (⟨33, []⟩),               Arg.at (⟨35, []⟩)]              31 }
private theorem altAt30 : code54102[30]? = some altBb30 := rfl
private def altBb31 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨32, []⟩)])],    last := End.goto 35 }
private theorem altAt31 : code54102[31]? = some altBb31 := rfl
private def altBb35 : Code := { body := [],    last := End.switch (Arg.at (⟨40, []⟩)) [(0, 36)] (some 39) }
private theorem altAt35 : code54102[35]? = some altBb35 := rfl
private def altBb36 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 38 }
private theorem altAt36 : code54102[36]? = some altBb36 := rfl
private def altBb38 : Code := { body := [], last := End.ret }
private theorem altAt38 : code54102[38]? = some altBb38 := rfl
private def altBb39 : Code := { body := [], last := End.drop (⟨4, []⟩) 36 }
private theorem altAt39 : code54102[39]? = some altBb39 := rfl
private def altBb40 : Code := { body := [((⟨47, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨48, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨47, []⟩))),             ((⟨49, []⟩),              Rhs.op                "Ne"                [Arg.size "std::mem::MaybeUninit<[ast::Expr; 1]>", Arg.nat 0]),             ((⟨50, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨48, []⟩), Arg.nat 0]),             ((⟨51, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨50, []⟩),                 Arg.at (⟨49, []⟩)]),             ((⟨52, []⟩),              Rhs.op "Not" [Arg.at (⟨51, []⟩)])],    last := End.check true (Arg.at (⟨52, []⟩)) 41 }
private theorem altAt40 : code54102[40]? = some altBb40 := rfl
private def altBb41 : Code := { body := [((⟨41, [Step.deref,                         Step.field 1,                         Step.field 0]⟩),              Rhs.make "[]" [Arg.at (⟨11, []⟩)]),             ((⟨5, []⟩),              Rhs.use (Arg.at (⟨6, []⟩)))],    last := End.call              (⟨4, []⟩)              "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>"              [Arg.at (⟨5, []⟩)]              9 }
private theorem altAt41 : code54102[41]? = some altBb41 := rfl

macro "ablock" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,Cast.eval,
      world,identify,transfer,serviceVecDeref,serviceLast,serviceLen,servicePop,servicePush,serviceDropVec,serviceAltMapNone,serviceAltMapSome,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,closingLook,allocation,expr,span,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

private theorem altDone (invoke : Invoke) (s : Store) (owner child : Val)
    (flag : s 40 = .bool true) (held : s 0 = .node "Ok" [child])
    (vec : s 4 = .node "slice" []) (mem : s 101 = .released) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54102 35 s
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = owner ∧
        t 4 = .released ∧ t allocation = .released) := by
  ablock altAt35 [altBb35,flag,held,vec,state,mem]
  ablock altAt39 [altBb39,flag,held,vec,state,mem]
  ablock altAt36 [altBb36,flag,held,vec,state,mem]
  refine Returns.done altAt38 rfl (by rfl) ?_
  simp [Store.set,parserOwner,allocation,held,mem,state]

private theorem altTail (invoke : Invoke) (s : Store) (owner kind : Val)
    (start lo hi : Nat) (vec : s 4 = .node "slice" [expr kind lo hi])
    (flag : s 40 = .bool true) (atStart : s 2 = .nat start)
    (mem : s 101 = .released) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54102 23 s
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = owner ∧
        t 4 = .released ∧ t allocation = .released) := by
  simp only [expr,span] at vec
  ablock altAt23 [altBb23,flag,vec,state,atStart,mem]
  ablock altAt24 [altBb24,flag,vec,state,atStart,mem]
  have readLast : readRef (((s.set 28 (.ref 4 [])).set 27 (.ref 4 [])).set 26 (.node "Some" [.ref 4 [0]])) (.ref 4 [0]) =
      some (expr kind lo hi) := by simp [readRef,sub,Store.set,vec,expr,span]
  have mapped := serviceAltMapSome _ _ _ _ _ readLast
  ablock altAt25 [altBb25,layoutName,ty,flag,vec,state,atStart,mem,mapped]
  ablock altAt26 [altBb26,flag,vec,state,atStart,mem]
  ablock altAt27 [altBb27,flag,vec,state,atStart,mem]
  ablock altAt28 [altBb28,flag,vec,state,atStart,mem]
  ablock altAt29 [altBb29,flag,vec,state,atStart,mem]
  ablock altAt30 [altBb30,flag,vec,state,atStart,mem]
  ablock altAt31 [altBb31,flag,vec,state,atStart,mem]
  apply altDone
  all_goals simp [Store.set,flag,vec,state,expr,span,mem]

private theorem altStop (invoke : Invoke) (s : Store) (owner kind : Val)
    (start lo hi : Nat) (close : Option Nat)
    (vec : s 4 = .node "slice" [expr kind lo hi])
    (flag : s 40 = .bool true) (atStart : s 2 = .nat start)
    (mem : s 101 = .released) (state : s 100 = owner)
    (self : s 1 = .ref parserOwner [])
    (peeked : invoke .peek owner = some (closingLook close,owner)) :
    Returns (world fixed {} invoke) code54102 10 s
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = owner ∧
        t 4 = .released ∧ t allocation = .released) := by
  change s 1 = .ref 100 [] at self
  simp only [expr,span] at vec
  ablock altAt10 [altBb10,self,state,peeked,vec,flag,atStart,mem]
  cases close with
  | none =>
    ablock altAt11 [altBb11,self,state,peeked,vec,flag,atStart,mem]
    ablock altAt12 [altBb12,self,state,peeked,vec,flag,atStart,mem]
    ablock altAt15 [altBb15,self,state,peeked,vec,flag,atStart,mem]
    apply altTail invoke _ owner kind start lo hi
    all_goals simp [Store.set,flag,vec,state,atStart,mem,expr,span]
  | some offset =>
    ablock altAt11 [altBb11,self,state,peeked,vec,flag,atStart,mem]
    ablock altAt13 [altBb13,self,state,peeked,vec,flag,atStart,mem]
    ablock altAt12 [altBb12,self,state,peeked,vec,flag,atStart,mem]
    ablock altAt15 [altBb15,self,state,peeked,vec,flag,atStart,mem]
    apply altTail invoke _ owner kind start lo hi
    all_goals simp [Store.set,flag,vec,state,atStart,mem,expr,span]

private theorem align8 (invoke : Invoke) : layoutAlignment (world fixed {} invoke) ty = some 8 := rfl
private theorem size48 (invoke : Invoke) : layoutSize (world fixed {} invoke) ty = some 48 := rfl
private theorem sub8 : wordBinary "Sub" 64 8 1 = some (.nat 7) := rfl
private theorem and8 : binary "BitAnd" 8 7 = some (.nat 0) := rfl

/-- Singleton alternation, including Box creation/checks/release and the
actual singleton-vector constructor and final drop. -/
theorem altSingleton (invoke : Invoke) (owner next kind : Val)
    (start lo hi : Nat) (close : Option Nat)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (concatenated : invoke .concat owner = some (.node "Ok" [expr kind lo hi],next))
    (stopped : invoke .peek next = some (closingLook close,next)) :
    Returns (world fixed {} invoke) code54102 0 (frame owner)
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = next ∧
        t 4 = .released ∧ t allocation = .released) := by
  simp only [expr,span] at concatenated
  ablock altAt0 [altBb0,offsetCall,concatenated,stopped]
  ablock altAt1 [altBb1,service,fresh,ty,offsetCall,concatenated,stopped]
  ablock altAt2 [altBb2,offsetCall,concatenated,stopped]
  ablock altAt3 [altBb3,offsetCall,concatenated,stopped]
  ablock altAt4 [altBb4,offsetCall,concatenated,stopped]
  ablock altAt6 [altBb6,layoutAlignment,layoutName,ty,sub8,and8,offsetCall,concatenated,stopped] -- physical layout check
  ablock altAt40 [altBb40,layoutSize,layoutName,ty,offsetCall,concatenated,stopped] -- non-null check
  ablock altAt41 [altBb41,service,ty,offsetCall,concatenated,stopped] -- write / assume_init
  ablock altAt9 [altBb9,offsetCall,concatenated,stopped]
  apply altStop invoke _ next kind start lo hi close
  all_goals first | exact stopped | rfl

end RegexRel.OneReader.ParserGroup
