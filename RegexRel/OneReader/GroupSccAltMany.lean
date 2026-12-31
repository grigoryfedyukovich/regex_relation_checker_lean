import RegexRel.OneReader.GroupSccFrames
import RegexRel.OneReader.GroupSccServices

/-! Multi-branch alternative constructor tail. This proves the actual
last-map span, length discriminant, and moved vector constructor. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
private def amBb23 : Code := { body := [((⟨28, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨27, []⟩)              "<Vec<Expr> as Deref>::deref"              [Arg.at (⟨28, []⟩)]              24 }
private theorem amAt23 : code54102[23]? = some amBb23 := rfl
private def amBb24 : Code := { body := [],    last := End.call              (⟨26, []⟩)              "core::slice::<impl [Expr]>::last"              [Arg.at (⟨27, []⟩)]              25 }
private theorem amAt24 : code54102[24]? = some amBb24 := rfl
private def amBb25 : Code := { body := [],    last := End.call              (⟨25, []⟩)              "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>"              [Arg.at (⟨26, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:123:39: 123:45}"]              26 }
private theorem amAt25 : code54102[25]? = some amBb25 := rfl
private def amBb26 : Code := { body := [],    last := End.call              (⟨24, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨25, []⟩), Arg.at (⟨2, []⟩)]              27 }
private theorem amAt26 : code54102[26]? = some amBb26 := rfl
private def amBb27 : Code := { body := [((⟨31, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨30, []⟩)              "Vec::<Expr>::len"              [Arg.at (⟨31, []⟩)]              28 }
private theorem amAt27 : code54102[27]? = some amBb27 := rfl
private def amBb28 : Code := { body := [((⟨29, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨30, []⟩), Arg.nat 1])],    last := End.switch (Arg.at (⟨29, []⟩)) [(0, 32)] (some 29) }
private theorem amAt28 : code54102[28]? = some amBb28 := rfl
private def amBb32 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false)),             ((⟨38, []⟩),              Rhs.use (Arg.at (⟨4, []⟩))),             ((⟨37, []⟩),              Rhs.make "Alt" [Arg.at (⟨38, []⟩)])],    last := End.call              (⟨39, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨24, []⟩)]              33 }
private theorem amAt32 : code54102[32]? = some amBb32 := rfl
private def amBb33 : Code := { body := [],    last := End.call              (⟨36, []⟩)              "Expr::new"              [Arg.at (⟨37, []⟩),               Arg.at (⟨39, []⟩)]              34 }
private theorem amAt33 : code54102[33]? = some amBb33 := rfl
private def amBb34 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨36, []⟩)])],    last := End.goto 35 }
private theorem amAt34 : code54102[34]? = some amBb34 := rfl
private def amBb35 : Code := { body := [],    last := End.switch (Arg.at (⟨40, []⟩)) [(0, 36)] (some 39) }
private theorem amAt35 : code54102[35]? = some amBb35 := rfl
private def amBb36 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 38 }
private theorem amAt36 : code54102[36]? = some amBb36 := rfl
private def amBb38 : Code := { body := [], last := End.ret }
private theorem amAt38 : code54102[38]? = some amBb38 := rfl

macro "amStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      world,identify,transfer,serviceVecDeref,serviceLast,serviceLen,serviceAltMapSome,
      readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

theorem altTailMany (invoke : Invoke) (s : Store) (owner kind : Val)
    (before : List Val) (start lo hi : Nat) (nonempty : before ≠ [])
    (vec : s 4 = .node "slice" (before ++ [expr kind lo hi]))
    (flag : s 40 = .bool true) (atStart : s 2 = .nat start) (state : s 100 = owner)
    (mem : s 101 = .released) :
    Returns (world fixed {} invoke) code54102 23 s
      (fun t => t 0 = .node "Ok" [expr (.node "Alt" [.node "slice" (before ++ [expr kind lo hi])]) start hi] ∧
        t parserOwner = owner ∧ t 40 = .bool false ∧ t allocation = .released) := by
  have lengthNonzero : before.length ≠ 0 := by simpa using nonempty
  have lengthBeq : (before.length == 0) = false := by simp [lengthNonzero]
  have lengthNotOne : 1 ≠ before.length + 1 := by omega
  have lengthNotOne' : before.length + 1 ≠ 1 := Ne.symm lengthNotOne
  have last : (before ++ [expr kind lo hi]).getLast? = some (expr kind lo hi) := by simp
  have index : (before ++ [expr kind lo hi])[before.length]? = some (expr kind lo hi) := by simp
  amStep amAt23 [amBb23,vec,flag,atStart,state]
  amStep amAt24 [amBb24,vec,last,flag,atStart,state]
  have readLast : readRef (((s.set 28 (.ref 4 [])).set 27 (.ref 4 [])).set 26
      (.node "Some" [.ref 4 [before.length]])) (.ref 4 [before.length]) =
      some (expr kind lo hi) := by simp [readRef,sub,Store.set,vec,index]
  have mapped := serviceAltMapSome _ _ _ _ _ readLast
  amStep amAt25 [amBb25,vec,index,layoutName,ty,flag,atStart,state,mapped]
  amStep amAt26 [amBb26,vec,flag,atStart,state]
  amStep amAt27 [amBb27,vec,flag,atStart,state]
  amStep amAt28 [amBb28,lengthNotOne,lengthNotOne',nonempty,lengthNonzero,lengthBeq]
  amStep amAt32 [amBb32,vec,atStart,state]
  amStep amAt33 [amBb33]
  amStep amAt34 [amBb34]
  amStep amAt35 [amBb35]
  amStep amAt36 [amBb36]
  refine Returns.done amAt38 rfl rfl ?_
  simp [Store.set,parserOwner,allocation,state,mem,expr,span,vec,atStart]

end RegexRel.OneReader.ParserGroup
