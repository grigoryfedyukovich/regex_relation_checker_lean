import RegexRel.OneReader.GroupSccAlt
import RegexRel.OneReader.GroupSccAltLoop
import RegexRel.OneReader.GroupSccAltMany
import RegexRel.OneReader.GroupSccConcatTrace

/-! Complete successful alternative collector for any number of branch
iterations. A first compiled concat seeds the actual Box/Vec, and every
following separator is consumed before a real concat call and push. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def altResult (start : Nat) (branches : List PieceInfo) : Val :=
  match branches.reverse with
  | [] => emptyExpr start start
  | [a] => a.encoded
  | a :: _ :: _ => expr (.node "Alt" [.node "slice" (branches.map PieceInfo.encoded)]) start a.hi

private def altTraceBb0 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem altTraceAt0 : code54102[0]? = some altTraceBb0 := rfl
private def altTraceBb1 : Code := { body := [], last := End.call (⟨6, []⟩) "Box::<[Expr; 1]>::new_uninit" [] 2 }
private theorem altTraceAt1 : code54102[1]? = some altTraceBb1 := rfl
private def altTraceBb2 : Code := { body := [],    last := End.call              (⟨8, []⟩)              "Parser::<'_>::parse_concat"              [Arg.at (⟨1, []⟩)]              3 }
private theorem altTraceAt2 : code54102[2]? = some altTraceBb2 := rfl
private def altTraceBb3 : Code := { body := [],    last := End.call              (⟨7, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨8, []⟩)]              4 }
private theorem altTraceAt3 : code54102[3]? = some altTraceBb3 := rfl
private def altTraceBb4 : Code := { body := [((⟨9, []⟩), Rhs.disc (⟨7, []⟩))],    last := End.switch              (Arg.at (⟨9, []⟩))              [(0, 6), (1, 7)]              (some 5) }
private theorem altTraceAt4 : code54102[4]? = some altTraceBb4 := rfl
private def altTraceBb6 : Code := { body := [((⟨11, []⟩),              Rhs.use                (Arg.at                  (⟨7, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨41, []⟩),              Rhs.cast                (Cast.boxDeref "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.at (⟨6, [Step.field 0]⟩))),             ((⟨42, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨43, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨42, []⟩))),             ((⟨44, []⟩),              Rhs.wordOp                "Sub"                64                (Arg.alignment "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.nat 1)),             ((⟨45, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨43, []⟩),                 Arg.at (⟨44, []⟩)]),             ((⟨46, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨45, []⟩), Arg.nat 0])],    last := End.check true (Arg.at (⟨46, []⟩)) 40 }
private theorem altTraceAt6 : code54102[6]? = some altTraceBb6 := rfl
private def altTraceBb9 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 10 }
private theorem altTraceAt9 : code54102[9]? = some altTraceBb9 := rfl
private def altTraceBb10 : Code := { body := [((⟨14, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨14, []⟩)]              11 }
private theorem altTraceAt10 : code54102[10]? = some altTraceBb10 := rfl
private def altTraceBb11 : Code := { body := [((⟨15, []⟩), Rhs.disc (⟨13, []⟩))],    last := End.switch              (Arg.at (⟨15, []⟩))              [(1, 13), (0, 12)]              (some 5) }
private theorem altTraceAt11 : code54102[11]? = some altTraceBb11 := rfl
private def altTraceBb12 : Code := { body := [((⟨12, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 15 }
private theorem altTraceAt12 : code54102[12]? = some altTraceBb12 := rfl
private def altTraceBb13 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨13, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(124, 14)]              (some 12) }
private theorem altTraceAt13 : code54102[13]? = some altTraceBb13 := rfl
private def altTraceBb15 : Code := { body := [],    last := End.switch (Arg.at (⟨12, []⟩)) [(0, 23)] (some 16) }
private theorem altTraceAt15 : code54102[15]? = some altTraceBb15 := rfl
private def altTraceBb23 : Code := { body := [((⟨28, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨27, []⟩)              "<Vec<Expr> as Deref>::deref"              [Arg.at (⟨28, []⟩)]              24 }
private theorem altTraceAt23 : code54102[23]? = some altTraceBb23 := rfl
private def altTraceBb24 : Code := { body := [],    last := End.call              (⟨26, []⟩)              "core::slice::<impl [Expr]>::last"              [Arg.at (⟨27, []⟩)]              25 }
private theorem altTraceAt24 : code54102[24]? = some altTraceBb24 := rfl
private def altTraceBb25 : Code := { body := [],    last := End.call              (⟨25, []⟩)              "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>"              [Arg.at (⟨26, []⟩),               Arg.named "ZeroSized: {closure@src/parser.rs:123:39: 123:45}"]              26 }
private theorem altTraceAt25 : code54102[25]? = some altTraceBb25 := rfl
private def altTraceBb26 : Code := { body := [],    last := End.call              (⟨24, []⟩)              "std::option::Option::<usize>::unwrap_or"              [Arg.at (⟨25, []⟩), Arg.at (⟨2, []⟩)]              27 }
private theorem altTraceAt26 : code54102[26]? = some altTraceBb26 := rfl
private def altTraceBb27 : Code := { body := [((⟨31, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨30, []⟩)              "Vec::<Expr>::len"              [Arg.at (⟨31, []⟩)]              28 }
private theorem altTraceAt27 : code54102[27]? = some altTraceBb27 := rfl
private def altTraceBb28 : Code := { body := [((⟨29, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨30, []⟩), Arg.nat 1])],    last := End.switch (Arg.at (⟨29, []⟩)) [(0, 32)] (some 29) }
private theorem altTraceAt28 : code54102[28]? = some altTraceBb28 := rfl
private def altTraceBb29 : Code := { body := [((⟨34, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨33, []⟩)              "Vec::<Expr>::pop"              [Arg.at (⟨34, []⟩)]              30 }
private theorem altTraceAt29 : code54102[29]? = some altTraceBb29 := rfl
private def altTraceBb30 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.str "one branch"))],    last := End.call              (⟨32, []⟩)              "std::option::Option::<Expr>::expect"              [Arg.at (⟨33, []⟩),               Arg.at (⟨35, []⟩)]              31 }
private theorem altTraceAt30 : code54102[30]? = some altTraceBb30 := rfl
private def altTraceBb31 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨32, []⟩)])],    last := End.goto 35 }
private theorem altTraceAt31 : code54102[31]? = some altTraceBb31 := rfl
private def altTraceBb35 : Code := { body := [],    last := End.switch (Arg.at (⟨40, []⟩)) [(0, 36)] (some 39) }
private theorem altTraceAt35 : code54102[35]? = some altTraceBb35 := rfl
private def altTraceBb36 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 38 }
private theorem altTraceAt36 : code54102[36]? = some altTraceBb36 := rfl
private def altTraceBb38 : Code := { body := [], last := End.ret }
private theorem altTraceAt38 : code54102[38]? = some altTraceBb38 := rfl
private def altTraceBb39 : Code := { body := [], last := End.drop (⟨4, []⟩) 36 }
private theorem altTraceAt39 : code54102[39]? = some altTraceBb39 := rfl
private def altTraceBb40 : Code := { body := [((⟨47, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨48, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨47, []⟩))),             ((⟨49, []⟩),              Rhs.op                "Ne"                [Arg.size "std::mem::MaybeUninit<[ast::Expr; 1]>", Arg.nat 0]),             ((⟨50, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨48, []⟩), Arg.nat 0]),             ((⟨51, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨50, []⟩),                 Arg.at (⟨49, []⟩)]),             ((⟨52, []⟩),              Rhs.op "Not" [Arg.at (⟨51, []⟩)])],    last := End.check true (Arg.at (⟨52, []⟩)) 41 }
private theorem altTraceAt40 : code54102[40]? = some altTraceBb40 := rfl
private def altTraceBb41 : Code := { body := [((⟨41, [Step.deref,                         Step.field 1,                         Step.field 0]⟩),              Rhs.make "[]" [Arg.at (⟨11, []⟩)]),             ((⟨5, []⟩),              Rhs.use (Arg.at (⟨6, []⟩)))],    last := End.call              (⟨4, []⟩)              "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>"              [Arg.at (⟨5, []⟩)]              9 }
private theorem altTraceAt41 : code54102[41]? = some altTraceBb41 := rfl

private theorem altTraceDone (invoke : Invoke) (s : Store) (owner child : Val)
    (flag : s 40 = .bool true) (held : s 0 = .node "Ok" [child])
    (vec : s 4 = .node "slice" []) (mem : s 101 = .released) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54102 35 s
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = owner ∧
        t 4 = .released ∧ t allocation = .released) := by
  ablock altTraceAt35 [altTraceBb35,flag,held,vec,state,mem]
  ablock altTraceAt39 [altTraceBb39,flag,held,vec,state,mem]
  ablock altTraceAt36 [altTraceBb36,flag,held,vec,state,mem]
  refine Returns.done altTraceAt38 rfl (by rfl) ?_
  simp [Store.set,parserOwner,allocation,held,mem,state]

private theorem altTraceSingleTail (invoke : Invoke) (s : Store) (owner kind : Val)
    (start lo hi : Nat) (vec : s 4 = .node "slice" [expr kind lo hi])
    (flag : s 40 = .bool true) (atStart : s 2 = .nat start)
    (mem : s 101 = .released) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54102 23 s
      (fun t => t 0 = .node "Ok" [expr kind lo hi] ∧ t parserOwner = owner ∧
        t 4 = .released ∧ t allocation = .released) := by
  simp only [expr,span] at vec
  ablock altTraceAt23 [altTraceBb23,flag,vec,state,atStart,mem]
  ablock altTraceAt24 [altTraceBb24,flag,vec,state,atStart,mem]
  have readLast : readRef (((s.set 28 (.ref 4 [])).set 27 (.ref 4 [])).set 26 (.node "Some" [.ref 4 [0]])) (.ref 4 [0]) =
      some (expr kind lo hi) := by simp [readRef,sub,Store.set,vec,expr,span]
  have mapped := serviceAltMapSome _ _ _ _ _ readLast
  ablock altTraceAt25 [altTraceBb25,layoutName,ty,flag,vec,state,atStart,mem,mapped]
  ablock altTraceAt26 [altTraceBb26,flag,vec,state,atStart,mem]
  ablock altTraceAt27 [altTraceBb27,flag,vec,state,atStart,mem]
  ablock altTraceAt28 [altTraceBb28,flag,vec,state,atStart,mem]
  ablock altTraceAt29 [altTraceBb29,flag,vec,state,atStart,mem]
  ablock altTraceAt30 [altTraceBb30,flag,vec,state,atStart,mem]
  ablock altTraceAt31 [altTraceBb31,flag,vec,state,atStart,mem]
  apply altTraceDone
  all_goals simp [Store.set,flag,vec,state,expr,span,mem]

private theorem traceAlign8 (invoke : Invoke) : layoutAlignment (world fixed {} invoke) ty = some 8 := rfl
private theorem traceSize48 (invoke : Invoke) : layoutSize (world fixed {} invoke) ty = some 48 := rfl
private theorem traceSub8 : wordBinary "Sub" 64 8 1 = some (.nat 7) := rfl
private theorem traceAnd8 : binary "BitAnd" 8 7 = some (.nat 0) := rfl


/-- The real alt tail is selected for any nonempty vector of branch ASTs. -/
theorem altFinish (invoke : Invoke) (s : Store) (owner : Val) (start : Nat)
    (branches : List PieceInfo) (nonempty : branches ≠ [])
    (vec : s 4 = .node "slice" (branches.map PieceInfo.encoded))
    (flag : s 40 = .bool true) (atStart : s 2 = .nat start)
    (mem : s 101 = .released) (state : s 100 = owner) :
    Returns (world fixed {} invoke) code54102 23 s
      (fun t => t 0 = .node "Ok" [altResult start branches] ∧ t parserOwner = owner ∧ t allocation = .released) := by
  induction branches using List.reverseRecOn with
  | nil => contradiction
  | append_singleton pre last ih =>
    rcases last with ⟨kind,lo,hi⟩
    cases pre with
    | nil =>
      exact groupWeaken (altTraceSingleTail invoke s owner kind start lo hi vec flag atStart mem state)
        (fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩)
    | cons p ps =>
      have held : s 4 = .node "slice" ((p::ps).map PieceInfo.encoded ++ [expr kind lo hi]) := by
        simpa [List.map_append,PieceInfo.encoded] using vec
      have nonempty : (p::ps).map PieceInfo.encoded ≠ [] := by simp
      have body := altTailMany invoke s owner kind ((p::ps).map PieceInfo.encoded) start lo hi
        nonempty held flag atStart state mem
      apply groupWeaken body
      intro t h
      refine ⟨?_,h.2.1,h.2.2.2⟩
      rw [h.1]
      unfold altResult
      rw [List.reverse_append]
      cases rev : (p::ps).reverse with
      | nil => simp at rev
      | cons first rest => simp [List.map_append,PieceInfo.encoded]

private theorem altTraceStop (invoke : Invoke) (s : Store) (owner : Val)
    (close : Option Nat) (P : Store → Prop)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (peeked : invoke .peek owner = some (closingLook close,owner))
    (tail : ∀ t : Store, t 4 = s 4 → t 40 = s 40 → t 2 = s 2 → t 101 = s 101 →
      t 100 = owner → Returns (world fixed {} invoke) code54102 23 t P) :
    Returns (world fixed {} invoke) code54102 10 s P := by
  change s 1 = .ref 100 [] at self
  ablock altTraceAt10 [altTraceBb10,self,state,peeked]
  cases close with
  | none =>
    ablock altTraceAt11 [altTraceBb11,self,state,peeked]
    ablock altTraceAt12 [altTraceBb12,self,state,peeked]
    ablock altTraceAt15 [altTraceBb15,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]
  | some offset =>
    ablock altTraceAt11 [altTraceBb11,self,state,peeked]
    ablock altTraceAt13 [altTraceBb13,self,state,peeked]
    ablock altTraceAt12 [altTraceBb12,self,state,peeked]
    ablock altTraceAt15 [altTraceBb15,self,state,peeked]
    apply tail
    all_goals simp [Store.set,state]

inductive BranchTrace (invoke : Invoke) : Val → Val → List PieceInfo → Prop
  | stop (owner : Val) (close : Option Nat) :
      invoke .peek owner = some (closingLook close,owner) → BranchTrace invoke owner owner []
  | more {owner bumped next final : Val} {pieces : List PieceInfo}
      (piece : PieceInfo) (offset : Nat) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char '|']],owner) →
      invoke .bump owner = some (.node "Some" [.node "" [.nat offset,.char '|']],bumped) →
      invoke .concat bumped = some (.node "Ok" [piece.encoded],next) →
      BranchTrace invoke next final pieces →
      BranchTrace invoke owner final (piece::pieces)

theorem altLoopTrace (invoke : Invoke) (owner final : Val) (pieces : List PieceInfo)
    (trace : BranchTrace invoke owner final pieces) (s : Store) (start : Nat)
    (pre : List PieceInfo) (nonempty : pre ≠ [])
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" (pre.map PieceInfo.encoded)) (flag : s 40 = .bool true)
    (atStart : s 2 = .nat start) (mem : s 101 = .released) :
    Returns (world fixed {} invoke) code54102 10 s
      (fun t => t 0 = .node "Ok" [altResult start (pre ++ pieces)] ∧
        t parserOwner = final ∧ t allocation = .released) := by
  induction trace generalizing s pre with
  | stop owner close peeked =>
    apply altTraceStop invoke s owner close _ self state peeked
    intro t v f st m ow
    simpa using altFinish invoke t owner start pre nonempty (v.trans vec) (f.trans flag)
      (st.trans atStart) (m.trans mem) ow
  | @more owner bumped next final pieces piece offset peeked bumpedCall concatCall trace ih =>
    rcases piece with ⟨kind,lo,hi⟩
    apply altPushOne invoke s owner bumped next kind (pre.map PieceInfo.encoded) start lo hi offset
      self state vec flag atStart mem peeked bumpedCall concatCall
    intro t se ow vs fl st m
    have newer : t 4 = .node "slice" ((pre ++ [PieceInfo.mk kind lo hi]).map PieceInfo.encoded) := by
      simpa [List.map_append,PieceInfo.encoded] using vs
    have hnonempty : pre ++ [PieceInfo.mk kind lo hi] ≠ [] := by simp
    have usingIH := ih t (pre ++ [PieceInfo.mk kind lo hi]) hnonempty se ow newer fl st m
    simpa only [List.append_assoc,List.singleton_append] using usingIH

/-- Entire compiled alt body on a successful arbitrary-length branch
trace: first concat, actual Box initialization checks, repeated separator
and concat transfers, actual map/length tail, moved-or-dropped vector. -/
theorem altTraceReturns (invoke : Invoke) (owner next final : Val) (start : Nat)
    (first : PieceInfo) (later : List PieceInfo)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (firstCall : invoke .concat owner = some (.node "Ok" [first.encoded],next))
    (trace : BranchTrace invoke next final later) :
    Returns (world fixed {} invoke) code54102 0 (frame owner)
      (fun t => t 0 = .node "Ok" [altResult start (first::later)] ∧
        t parserOwner = final ∧ t allocation = .released) := by
  rcases first with ⟨kind,lo,hi⟩
  simp only [PieceInfo.encoded,expr,span] at firstCall
  ablock altTraceAt0 [altTraceBb0,offsetCall,firstCall]
  ablock altTraceAt1 [altTraceBb1,service,fresh,ty,offsetCall,firstCall]
  ablock altTraceAt2 [altTraceBb2,offsetCall,firstCall]
  ablock altTraceAt3 [altTraceBb3]
  ablock altTraceAt4 [altTraceBb4]
  ablock altTraceAt6 [altTraceBb6,layoutAlignment,layoutName,ty,traceSub8,traceAnd8]
  ablock altTraceAt40 [altTraceBb40,layoutSize,layoutName,ty]
  ablock altTraceAt41 [altTraceBb41,service,ty]
  ablock altTraceAt9 [altTraceBb9]
  simpa using altLoopTrace invoke next final later trace _ start [PieceInfo.mk kind lo hi]
    (by simp) rfl rfl rfl rfl rfl rfl

end RegexRel.OneReader.ParserGroup
