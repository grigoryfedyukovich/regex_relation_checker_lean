import RegexRel.OneReader.GroupSccAltTrace

/-! Actual alternative error paths. First-branch failure drops the
uninitialized box; later failure drops the accumulated vector. A
successful prefix of arbitrarily many branches is handled by induction. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
private def altErrBb0 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem altErrAt0 : code54102[0]? = some altErrBb0 := rfl
private def altErrBb1 : Code := { body := [], last := End.call (⟨6, []⟩) "Box::<[Expr; 1]>::new_uninit" [] 2 }
private theorem altErrAt1 : code54102[1]? = some altErrBb1 := rfl
private def altErrBb2 : Code := { body := [],    last := End.call              (⟨8, []⟩)              "Parser::<'_>::parse_concat"              [Arg.at (⟨1, []⟩)]              3 }
private theorem altErrAt2 : code54102[2]? = some altErrBb2 := rfl
private def altErrBb3 : Code := { body := [],    last := End.call              (⟨7, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨8, []⟩)]              4 }
private theorem altErrAt3 : code54102[3]? = some altErrBb3 := rfl
private def altErrBb4 : Code := { body := [((⟨9, []⟩), Rhs.disc (⟨7, []⟩))],    last := End.switch              (Arg.at (⟨9, []⟩))              [(0, 6), (1, 7)]              (some 5) }
private theorem altErrAt4 : code54102[4]? = some altErrBb4 := rfl
private def altErrBb6 : Code := { body := [((⟨11, []⟩),              Rhs.use                (Arg.at                  (⟨7, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨41, []⟩),              Rhs.cast                (Cast.boxDeref "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.at (⟨6, [Step.field 0]⟩))),             ((⟨42, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨43, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨42, []⟩))),             ((⟨44, []⟩),              Rhs.wordOp                "Sub"                64                (Arg.alignment "std::mem::MaybeUninit<[ast::Expr; 1]>")                (Arg.nat 1)),             ((⟨45, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨43, []⟩),                 Arg.at (⟨44, []⟩)]),             ((⟨46, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨45, []⟩), Arg.nat 0])],    last := End.check true (Arg.at (⟨46, []⟩)) 40 }
private theorem altErrAt6 : code54102[6]? = some altErrBb6 := rfl
private def altErrBb10 : Code := { body := [((⟨14, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨14, []⟩)]              11 }
private theorem altErrAt10 : code54102[10]? = some altErrBb10 := rfl
private def altErrBb11 : Code := { body := [((⟨15, []⟩), Rhs.disc (⟨13, []⟩))],    last := End.switch              (Arg.at (⟨15, []⟩))              [(1, 13), (0, 12)]              (some 5) }
private theorem altErrAt11 : code54102[11]? = some altErrBb11 := rfl
private def altErrBb13 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨13, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(124, 14)]              (some 12) }
private theorem altErrAt13 : code54102[13]? = some altErrBb13 := rfl
private def altErrBb14 : Code := { body := [((⟨12, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 15 }
private theorem altErrAt14 : code54102[14]? = some altErrBb14 := rfl
private def altErrBb15 : Code := { body := [],    last := End.switch (Arg.at (⟨12, []⟩)) [(0, 23)] (some 16) }
private theorem altErrAt15 : code54102[15]? = some altErrBb15 := rfl
private def altErrBb16 : Code := { body := [],    last := End.call              (⟨16, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              17 }
private theorem altErrAt16 : code54102[16]? = some altErrBb16 := rfl
private def altErrBb17 : Code := { body := [((⟨18, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨20, []⟩)              "Parser::<'_>::parse_concat"              [Arg.at (⟨1, []⟩)]              18 }
private theorem altErrAt17 : code54102[17]? = some altErrBb17 := rfl
private def altErrBb18 : Code := { body := [],    last := End.call              (⟨19, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨20, []⟩)]              19 }
private theorem altErrAt18 : code54102[18]? = some altErrBb18 := rfl
private def altErrBb19 : Code := { body := [((⟨21, []⟩), Rhs.disc (⟨19, []⟩))],    last := End.switch              (Arg.at (⟨21, []⟩))              [(0, 20), (1, 21)]              (some 5) }
private theorem altErrAt19 : code54102[19]? = some altErrBb19 := rfl

private def altErrBb7 : Code := { body := [((⟨10,[]⟩),Rhs.use (Arg.at (⟨7,[Step.variant "Break",Step.field 0]⟩)))], last := End.call (⟨0,[]⟩) "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at (⟨10,[]⟩)] 8 }
private theorem altErrAt7 : code54102[7]? = some altErrBb7 := rfl
private def altErrBb8 : Code := { body := [], last := End.drop (⟨6,[]⟩) 37 }
private theorem altErrAt8 : code54102[8]? = some altErrBb8 := rfl
private def altErrBb21 : Code := { body := [((⟨22,[]⟩),Rhs.use (Arg.at (⟨19,[Step.variant "Break",Step.field 0]⟩)))], last := End.call (⟨0,[]⟩) "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at (⟨22,[]⟩)] 22 }
private theorem altErrAt21 : code54102[21]? = some altErrBb21 := rfl
private def altErrBb22 : Code := { body := [], last := End.drop (⟨4,[]⟩) 37 }
private theorem altErrAt22 : code54102[22]? = some altErrBb22 := rfl
private def altErrBb37 : Code := { body := [((⟨40,[]⟩),Rhs.use (Arg.bool false))], last := End.goto 38 }
private theorem altErrAt37 : code54102[37]? = some altErrBb37 := rfl
private def altErrBb38 : Code := { body := [], last := End.ret }
private theorem altErrAt38 : code54102[38]? = some altErrBb38 := rfl

private def altErrBb9 : Code := { body := [((⟨40, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 10 }
private theorem altErrAt9 : code54102[9]? = some altErrBb9 := rfl
private def altErrBb40 : Code := { body := [((⟨47, []⟩),              Rhs.cast                (Cast.erasePointer)                (Arg.at (⟨41, []⟩))),             ((⟨48, []⟩),              Rhs.cast                (Cast.pointerAddress)                (Arg.at (⟨47, []⟩))),             ((⟨49, []⟩),              Rhs.op                "Ne"                [Arg.size "std::mem::MaybeUninit<[ast::Expr; 1]>", Arg.nat 0]),             ((⟨50, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨48, []⟩), Arg.nat 0]),             ((⟨51, []⟩),              Rhs.op                "BitAnd"                [Arg.at (⟨50, []⟩),                 Arg.at (⟨49, []⟩)]),             ((⟨52, []⟩),              Rhs.op "Not" [Arg.at (⟨51, []⟩)])],    last := End.check true (Arg.at (⟨52, []⟩)) 41 }
private theorem altErrAt40 : code54102[40]? = some altErrBb40 := rfl
private def altErrBb41 : Code := { body := [((⟨41, [Step.deref,                         Step.field 1,                         Step.field 0]⟩),              Rhs.make "[]" [Arg.at (⟨11, []⟩)]),             ((⟨5, []⟩),              Rhs.use (Arg.at (⟨6, []⟩)))],    last := End.call              (⟨4, []⟩)              "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>"              [Arg.at (⟨5, []⟩)]              9 }
private theorem altErrAt41 : code54102[41]? = some altErrBb41 := rfl
private theorem altErrSub8 : wordBinary "Sub" 64 8 1 = some (.nat 7) := rfl
private theorem altErrAnd8 : binary "BitAnd" 8 7 = some (.nat 0) := rfl

theorem altFirstError (invoke : Invoke) (owner final error : Val) (start : Nat)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (failed : invoke .concat owner = some (.node "Err" [error],final)) :
    Returns (world fixed {} invoke) code54102 0 (frame owner)
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t allocation = .released ∧ t 40 = .bool false) := by
  ablock altErrAt0 [altErrBb0,offsetCall,failed]
  ablock altErrAt1 [altErrBb1,service,fresh,ty,offsetCall,failed]
  ablock altErrAt2 [altErrBb2,offsetCall,failed]
  ablock altErrAt3 [altErrBb3]
  ablock altErrAt4 [altErrBb4]
  ablock altErrAt7 [altErrBb7]
  ablock altErrAt8 [altErrBb8,ty,layoutName,service]
  ablock altErrAt37 [altErrBb37]
  refine Returns.done altErrAt38 rfl rfl ?_
  simp [Store.set,parserOwner,allocation,frame]

theorem altLaterFailOne (invoke : Invoke) (s : Store) (owner bumped final error : Val)
    (xs : List Val) (barOffset : Nat)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" xs) (mem : s 101 = .released)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat barOffset,.char '|']],owner))
    (bumpedCall : invoke .bump owner = some (.node "Some" [.node "" [.nat barOffset,.char '|']],bumped))
    (failed : invoke .concat bumped = some (.node "Err" [error],final)) :
    Returns (world fixed {} invoke) code54102 10 s
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t allocation = .released ∧ t 40 = .bool false) := by
  change s 1 = .ref 100 [] at self
  barStep altErrAt10 [altErrBb10,self,state,peeked,vec,mem]
  barStep altErrAt11 [altErrBb11]
  barStep altErrAt13 [altErrBb13]
  barStep altErrAt14 [altErrBb14]
  barStep altErrAt15 [altErrBb15]
  barStep altErrAt16 [altErrBb16,self,state,bumpedCall]
  barStep altErrAt17 [altErrBb17,self,failed,vec,mem]
  barStep altErrAt18 [altErrBb18]
  barStep altErrAt19 [altErrBb19]
  barStep altErrAt21 [altErrBb21]
  barStep altErrAt22 [altErrBb22,vec,dropArgs,finishDrop,serviceDropVec]
  barStep altErrAt37 [altErrBb37]
  refine Returns.done altErrAt38 rfl rfl ?_
  simp [Store.set,parserOwner,allocation,mem]

inductive BranchErrorTrace (invoke : Invoke) : Val → Val → Val → Prop
  | error {owner bumped final error : Val} (offset : Nat) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char '|']],owner) →
      invoke .bump owner = some (.node "Some" [.node "" [.nat offset,.char '|']],bumped) →
      invoke .concat bumped = some (.node "Err" [error],final) →
      BranchErrorTrace invoke owner final error
  | more {owner bumped next final err : Val} (piece : PieceInfo) (offset : Nat) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char '|']],owner) →
      invoke .bump owner = some (.node "Some" [.node "" [.nat offset,.char '|']],bumped) →
      invoke .concat bumped = some (.node "Ok" [piece.encoded],next) →
      BranchErrorTrace invoke next final err → BranchErrorTrace invoke owner final err

theorem altErrorTraceLoop (invoke : Invoke) (owner final err : Val)
    (trace : BranchErrorTrace invoke owner final err) (s : Store) (start : Nat) (before : List Val)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" before) (flag : s 40 = .bool true)
    (atStart : s 2 = .nat start) (mem : s 101 = .released) :
    Returns (world fixed {} invoke) code54102 10 s
      (fun t => t 0 = .node "Err" [err] ∧ t parserOwner = final ∧
        t allocation = .released ∧ t 40 = .bool false) := by
  induction trace generalizing s before with
  | error offset peeked bumped failed =>
    exact altLaterFailOne _ _ _ _ _ _ before offset self state vec mem peeked bumped failed
  | @more owner bumped next final err piece offset peeked bumpedCall concatCall trace ih =>
    rcases piece with ⟨kind,lo,hi⟩
    apply altPushOne invoke s owner bumped next kind before start lo hi offset
      self state vec flag atStart mem peeked bumpedCall concatCall
    intro t se ow vs fl st m
    exact ih t (before ++ [expr kind lo hi]) se ow vs fl st m

theorem altLaterErrorReturns (invoke : Invoke) (owner next final err : Val) (start : Nat)
    (first : PieceInfo) (offsetCall : invoke .offset owner = some (.nat start,owner))
    (firstCall : invoke .concat owner = some (.node "Ok" [first.encoded],next))
    (trace : BranchErrorTrace invoke next final err) :
    Returns (world fixed {} invoke) code54102 0 (frame owner)
      (fun t => t 0 = .node "Err" [err] ∧ t parserOwner = final ∧
        t allocation = .released ∧ t 40 = .bool false) := by
  rcases first with ⟨kind,lo,hi⟩
  simp only [PieceInfo.encoded,expr,span] at firstCall
  ablock altErrAt0 [altErrBb0,offsetCall,firstCall]
  ablock altErrAt1 [altErrBb1,service,fresh,ty,offsetCall,firstCall]
  ablock altErrAt2 [altErrBb2,offsetCall,firstCall]
  ablock altErrAt3 [altErrBb3]
  ablock altErrAt4 [altErrBb4]
  ablock altErrAt6 [altErrBb6,layoutAlignment,layoutName,ty,altErrSub8,altErrAnd8]
  ablock altErrAt40 [altErrBb40,layoutSize,layoutName,ty]
  ablock altErrAt41 [altErrBb41,service,ty]
  ablock altErrAt9 [altErrBb9]
  exact altErrorTraceLoop _ _ _ _ trace _ start [expr kind lo hi] rfl rfl rfl rfl rfl rfl

end RegexRel.OneReader.ParserGroup
