import RegexRel.OneReader.GroupSccConcatTrace

/-! Every reachable error-propagation edge of parse_concat, including
actual residual conversion, Vec drop and ownership flag. Errors can arise
after an arbitrarily long successful prefix. This is a compositional
interpreter lemma; it does not assume that repeat agrees with the model. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
private def errCb0 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool false)),             ((⟨3, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨2, []⟩)              "Parser::<'_>::current_offset"              [Arg.at (⟨3, []⟩)]              1 }
private theorem errCa0 : code54411[0]? = some errCb0 := rfl
private def errCb1 : Code := { body := [], last := End.call (⟨4, []⟩) "Vec::<Expr>::new" [] 2 }
private theorem errCa1 : code54411[1]? = some errCb1 := rfl
private def errCb2 : Code := { body := [((⟨35, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 3 }
private theorem errCa2 : code54411[2]? = some errCb2 := rfl
private def errCb3 : Code := { body := [((⟨6, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨5, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨6, []⟩)]              4 }
private theorem errCa3 : code54411[3]? = some errCb3 := rfl
private def errCb4 : Code := { body := [((⟨7, []⟩), Rhs.disc (⟨5, []⟩))],    last := End.switch              (Arg.at (⟨7, []⟩))              [(1, 5), (0, 16)]              (some 12) }
private theorem errCa4 : code54411[4]? = some errCb4 := rfl
private def errCb5 : Code := { body := [((⟨8, []⟩),              Rhs.use                (Arg.at                  (⟨5, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨8, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(41, 7), (124, 7)]              (some 6) }
private theorem errCa5 : code54411[5]? = some errCb5 := rfl
private def errCb6 : Code := { body := [((⟨9, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 8 }
private theorem errCa6 : code54411[6]? = some errCb6 := rfl
private def errCb8 : Code := { body := [],    last := End.switch (Arg.at (⟨9, []⟩)) [(0, 9)] (some 16) }
private theorem errCa8 : code54411[8]? = some errCb8 := rfl
private def errCb9 : Code := { body := [((⟨11, []⟩), Rhs.ref (⟨4, []⟩))],    last := End.call              (⟨13, []⟩)              "Parser::<'_>::parse_repeat"              [Arg.at (⟨1, []⟩)]              10 }
private theorem errCa9 : code54411[9]? = some errCb9 := rfl
private def errCb10 : Code := { body := [],    last := End.call              (⟨12, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨13, []⟩)]              11 }
private theorem errCa10 : code54411[10]? = some errCb10 := rfl
private def errCb11 : Code := { body := [((⟨14, []⟩), Rhs.disc (⟨12, []⟩))],    last := End.switch              (Arg.at (⟨14, []⟩))              [(0, 13), (1, 14)]              (some 12) }
private theorem errCa11 : code54411[11]? = some errCb11 := rfl

private def errCb14 : Code := { body := [((⟨15, []⟩), Rhs.use (Arg.at (⟨12,[Step.variant "Break",Step.field 0]⟩)))], last := End.call (⟨0,[]⟩) "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [Arg.at (⟨15,[]⟩)] 15 }
private theorem errCa14 : code54411[14]? = some errCb14 := rfl
private def errCb15 : Code := { body := [], last := End.drop (⟨4,[]⟩) 33 }
private theorem errCa15 : code54411[15]? = some errCb15 := rfl
private def errCb33 : Code := { body := [((⟨35,[]⟩), Rhs.use (Arg.bool false))], last := End.goto 34 }
private theorem errCa33 : code54411[33]? = some errCb33 := rfl
private def errCb34 : Code := { body := [], last := End.ret }
private theorem errCa34 : code54411[34]? = some errCb34 := rfl

theorem concatFailOne (invoke : Invoke) (s : Store) (owner next error : Val)
    (xs : List Val) (lookOffset : Nat) (look : Char)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" xs)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat lookOffset,.char look]],owner))
    (notClose : 41 ≠ look.toNat) (notBar : 124 ≠ look.toNat)
    (failed : invoke .repeat owner = some (.node "Err" [error],next)) :
    Returns (world fixed {} invoke) code54411 3 s
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = next ∧ t 4 = .released ∧ t 35 = .bool false) := by
  change s 1 = .ref 100 [] at self
  concatLoopStep errCa3 [errCb3,self,state,peeked,vec]
  concatLoopStep errCa4 [errCb4,state,peeked,vec]
  concatLoopStep errCa5 [errCb5,state,peeked,notClose,notBar,vec]
  concatLoopStep errCa6 [errCb6]
  concatLoopStep errCa8 [errCb8]
  concatLoopStep errCa9 [errCb9,self,state,peeked,failed,vec]
  concatLoopStep errCa10 [errCb10]
  concatLoopStep errCa11 [errCb11]
  concatLoopStep errCa14 [errCb14]
  concatLoopStep errCa15 [errCb15,vec,dropArgs,finishDrop,service]
  concatLoopStep errCa33 [errCb33]
  refine Returns.done errCa34 rfl rfl ?_
  simp [Store.set,parserOwner]

inductive PieceErrorTrace (invoke : Invoke) : Val → Val → Val → Prop
  | error {owner next err : Val} (offset : Nat) (look : Char) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char look]],owner) →
      41 ≠ look.toNat → 124 ≠ look.toNat →
      invoke .repeat owner = some (.node "Err" [err],next) →
      PieceErrorTrace invoke owner next err
  | more {owner next final err : Val} (piece : PieceInfo) (offset : Nat) (look : Char) :
      invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char look]],owner) →
      41 ≠ look.toNat → 124 ≠ look.toNat →
      invoke .repeat owner = some (.node "Ok" [piece.encoded],next) →
      PieceErrorTrace invoke next final err → PieceErrorTrace invoke owner final err

theorem concatErrorTraceLoop (invoke : Invoke) (owner final error : Val)
    (trace : PieceErrorTrace invoke owner final error) (s : Store) (start : Nat) (before : List Val)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (vec : s 4 = .node "slice" before) (flag : s 35 = .bool true) (atStart : s 2 = .nat start) :
    Returns (world fixed {} invoke) code54411 3 s
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t 4 = .released ∧ t 35 = .bool false) := by
  induction trace generalizing s before with
  | error offset look peeked notClose notBar failed =>
    exact concatFailOne _ _ _ _ _ before offset look self state vec peeked notClose notBar failed
  | @more owner next final err piece offset look peeked notClose notBar repeated trace ih =>
    rcases piece with ⟨kind,lo,hi⟩
    apply concatPushOne invoke s owner next kind before start lo hi offset look
      self state vec flag atStart peeked notClose notBar repeated
    intro t se ow vs fl st
    exact ih t (before ++ [expr kind lo hi]) se ow vs fl st

theorem concatErrorReturns (invoke : Invoke) (owner final error : Val) (start : Nat)
    (offsetCall : invoke .offset owner = some (.nat start,owner))
    (trace : PieceErrorTrace invoke owner final error) :
    Returns (world fixed {} invoke) code54411 0 (frame owner)
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t 4 = .released ∧ t 35 = .bool false) := by
  gsblock errCa0 [errCb0,offsetCall]
  gsblock errCa1 [errCb1,offsetCall]
  gsblock errCa2 [errCb2,offsetCall]
  exact concatErrorTraceLoop _ _ _ _ trace _ start [] rfl rfl rfl rfl rfl

end RegexRel.OneReader.ParserGroup
