import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.GroupSccServices

/-! Actual multi-piece concat constructor path. The vector is moved into
the AST in this path, unlike the empty/single cases which explicitly
drop their emptied vector. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
private def manyBb16 : Code := { body := [((⟨21, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨20, []⟩)              "<Vec<Expr> as Deref>::deref"              [Arg.at (⟨21, []⟩)]              17 }
private theorem manyAt16 : code54411[16]? = some manyBb16 := rfl
private def manyBb17 : Code := { body := [],    last := End.call              (⟨19, []⟩)              "core::slice::<impl [Expr]>::last"              [Arg.at (⟨20, []⟩)]              18 }
private theorem manyAt17 : code54411[17]? = some manyBb17 := rfl
private def manyBb18 : Code := { body := [],    last := End.call              (⟨18, []⟩)              "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>"              [Arg.at (⟨19, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:140:36: 140:42}"]              19 }
private theorem manyAt18 : code54411[18]? = some manyBb18 := rfl
private def manyBb19 : Code := { body := [],    last := End.call              (⟨17, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨18, []⟩), Arg.at (⟨2, []⟩)]              20 }
private theorem manyAt19 : code54411[19]? = some manyBb19 := rfl
private def manyBb20 : Code := { body := [((⟨23, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨22, []⟩)              "Vec::<Expr>::len"              [Arg.at (⟨23, []⟩)]              21 }
private theorem manyAt20 : code54411[20]? = some manyBb20 := rfl
private def manyBb21 : Code := { body := [],    last := End.switch              (Arg.at (⟨22, []⟩))              [(0, 24), (1, 23)]              (some 22) }
private theorem manyAt21 : code54411[21]? = some manyBb21 := rfl
private def manyBb22 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false)),             ((⟨33, []⟩),              Rhs.use (Arg.at (⟨4, []⟩))),             ((⟨32, []⟩),              Rhs.make "Concat" [Arg.at (⟨33, []⟩)])],    last := End.call              (⟨34, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨17, []⟩)]              29 }
private theorem manyAt22 : code54411[22]? = some manyBb22 := rfl
private def manyBb29 : Code := { body := [],    last := End.call              (⟨31, []⟩)              "Expr::new"              [Arg.at (⟨32, []⟩),               Arg.at (⟨34, []⟩)]              30 }
private theorem manyAt29 : code54411[29]? = some manyBb29 := rfl
private def manyBb30 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨31, []⟩)])],    last := End.goto 31 }
private theorem manyAt30 : code54411[30]? = some manyBb30 := rfl
private def manyBb31 : Code := { body := [],    last := End.switch (Arg.at (⟨35, []⟩)) [(0, 32)] (some 35) }
private theorem manyAt31 : code54411[31]? = some manyBb31 := rfl
private def manyBb32 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 34 }
private theorem manyAt32 : code54411[32]? = some manyBb32 := rfl
private def manyBb34 : Code := { body := [], last := End.ret }
private theorem manyAt34 : code54411[34]? = some manyBb34 := rfl

macro "manyStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      world,identify,transfer,serviceVecDeref,serviceLast,serviceLen,serviceConcatMapSome,
      readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

/-- For an arbitrary nonempty previous vector, append the final typed
piece and prove the compiled many-concat tail returns its vector kind
with start-to-last-end span. The body executes the actual last-map
closure and the length discrimination; no expected AST is an oracle. -/
theorem concatTailMany (invoke : Invoke) (s : Store) (owner kind : Val)
    (before : List Val) (start lo hi : Nat) (nonempty : before ≠ [])
    (vec : s 4 = .node "slice" (before ++ [expr kind lo hi]))
    (flag : s 35 = .bool true) (atStart : s 2 = .nat start) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54411 16 s
      (fun t => t 0 = .node "Ok" [expr (.node "Concat" [.node "slice" (before ++ [expr kind lo hi])]) start hi] ∧
        t parserOwner = owner ∧ t 35 = .bool false) := by
  have lengthNonzero : before.length ≠ 0 := by simpa using nonempty
  have lengthNotOne : 1 ≠ before.length + 1 := by omega
  have lengthNotZero : 0 ≠ before.length + 1 := by omega
  have last : (before ++ [expr kind lo hi]).getLast? = some (expr kind lo hi) := by simp
  have index : (before ++ [expr kind lo hi])[before.length]? = some (expr kind lo hi) := by
    simp
  manyStep manyAt16 [manyBb16,vec,flag,atStart,state]
  manyStep manyAt17 [manyBb17,vec,last,flag,atStart,state]
  have readLast : readRef (((s.set 21 (.ref 4 [])).set 20 (.ref 4 [])).set 19
      (.node "Some" [.ref 4 [before.length]])) (.ref 4 [before.length]) =
      some (expr kind lo hi) := by simp [readRef,sub,Store.set,vec,index]
  have mapped := serviceConcatMapSome _ _ _ _ _ readLast
  manyStep manyAt18 [manyBb18,vec,index,layoutName,ty,flag,atStart,state,mapped]
  manyStep manyAt19 [manyBb19,vec,flag,atStart,state]
  manyStep manyAt20 [manyBb20,vec,flag,atStart,state]
  manyStep manyAt21 [manyBb21,lengthNotOne,lengthNotZero,nonempty]
  manyStep manyAt22 [manyBb22,vec,atStart,state]
  manyStep manyAt29 [manyBb29]
  manyStep manyAt30 [manyBb30]
  manyStep manyAt31 [manyBb31]
  manyStep manyAt32 [manyBb32]
  refine Returns.done manyAt34 rfl rfl ?_
  simp [Store.set,parserOwner,state,expr,span,vec,atStart]

end RegexRel.OneReader.ParserGroup
