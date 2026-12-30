import RegexRel.OneReader.ParserGroupLowered
/-! The exact no-quantifier repeat path, when the atom result is followed
by a closing parenthesis or by exhaustion. This module provides another
compositional step toward symbolic balanced-group induction; quantifier
success and error branches are not covered. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
private def bb0 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.call              (⟨4, []⟩)              "Parser::<'_>::parse_atom"              [Arg.at (⟨1, []⟩)]              1 }
private theorem bbAt0 : code54657[0]? = some bb0 := rfl
private def bb1 : Code := { body := [],    last := End.call              (⟨3, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨4, []⟩)]              2 }
private theorem bbAt1 : code54657[1]? = some bb1 := rfl
private def bb2 : Code := { body := [((⟨5, []⟩), Rhs.disc (⟨3, []⟩))],    last := End.switch              (Arg.at (⟨5, []⟩))              [(0, 4), (1, 5)]              (some 3) }
private theorem bbAt2 : code54657[2]? = some bb2 := rfl
private def bb4 : Code := { body := [((⟨7, []⟩),              Rhs.use                (Arg.at                  (⟨3, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨88, []⟩), Rhs.use (Arg.bool true)),             ((⟨2, []⟩),              Rhs.use (Arg.at (⟨7, []⟩))),             ((⟨12, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨11, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨12, []⟩)]              6 }
private theorem bbAt4 : code54657[4]? = some bb4 := rfl
private def bb6 : Code := { body := [((⟨13, []⟩), Rhs.disc (⟨11, []⟩))],    last := End.switch              (Arg.at (⟨13, []⟩))              [(1, 7), (0, 8)]              (some 3) }
private theorem bbAt6 : code54657[6]? = some bb6 := rfl
private def bb7 : Code := { body := [((⟨9, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨10, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨10, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(42, 13), (43, 12), (63, 11), (123, 10)]              (some 9) }
private theorem bbAt7 : code54657[7]? = some bb7 := rfl
private def bb8 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨8, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨8, []⟩)])],    last := End.goto 61 }
private theorem bbAt8 : code54657[8]? = some bb8 := rfl
private def bb9 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨35, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨35, []⟩)])],    last := End.goto 61 }
private theorem bbAt9 : code54657[9]? = some bb9 := rfl
private def bb58 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 59 }
private theorem bbAt58 : code54657[58]? = some bb58 := rfl
private def bb59 : Code := { body := [], last := End.ret }
private theorem bbAt59 : code54657[59]? = some bb59 := rfl
private def bb61 : Code := { body := [],    last := End.switch (Arg.at (⟨88, []⟩)) [(0, 58)] (some 60)  }
private theorem bbAt61 : code54657[61]? = some bb61 := rfl

def closingLook (close : Option Nat) : Val :=
  match close with
  | none => .node "None" []
  | some offset => .node "Some" [.node "" [.nat offset,.char ')']]

private theorem step0 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner nextOwner child : Val) (self : s 1 = .ref parserOwner [])
    (held : s parserOwner = owner) (atom : invoke .atom owner = some (.node "Ok" [child],nextOwner)) :
    advance (world fixed layout invoke) bb0 s = some (1,
      ((s.set 88 (.bool false)).set parserOwner nextOwner).set 4 (.node "Ok" [child])) := by
  change s 100 = owner at held
  simp [advance,bb0,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,identify,
    transfer,readRef,putRef,Store.set,parserOwner,self,held,atom]

private theorem step1 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (child : Val) (held : s 4 = .node "Ok" [child]) :
    advance (world fixed layout invoke) bb1 s = some (2,s.set 3 (.node "Continue" [child])) := by
  simp [advance,bb1,assignAll,Arg.eval,load,store,locate,sub,put,End.next,world,identify,service,held]

private theorem step2 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (child : Val) (held : s 3 = .node "Continue" [child]) :
    advance (world fixed layout invoke) bb2 s = some (4,s.set 5 (.nat 0)) := by
  simp [advance,bb2,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held]

private theorem step4 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner child : Val) (close : Option Nat)
    (held : s 3 = .node "Continue" [child]) (self : s 1 = .ref parserOwner [])
    (state : s parserOwner = owner)
    (peeked : invoke .peek owner = some (closingLook close,owner)) :
    advance (world fixed layout invoke) bb4 s = some (6,
      (((((s.set 7 child).set 88 (.bool true)).set 2 child).set 12 (.ref parserOwner [])).set parserOwner owner).set 11 (closingLook close)) := by
  change s 100 = owner at state
  simp [advance,bb4,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    world,identify,transfer,readRef,putRef,Store.set,parserOwner,self,state,held,peeked]

private theorem step6none (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (held : s 11 = closingLook none) :
    advance (world fixed layout invoke) bb6 s = some (8,s.set 13 (.nat 0)) := by
  simp [advance,bb6,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held,closingLook]

private theorem step6some (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (offset : Nat) (held : s 11 = closingLook (some offset)) :
    advance (world fixed layout invoke) bb6 s = some (7,s.set 13 (.nat 1)) := by
  simp [advance,bb6,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held,closingLook]

private theorem step7 (w : World) (s : Store) (offset : Nat) (held : s 11 = closingLook (some offset)) :
    advance w bb7 s = some (9,((s.set 9 (.nat offset)).set 10 (.char ')')).set 200 (.nat 41)) := by
  simp [advance,bb7,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
    Store.set,held,closingLook,ParserGroupCode.charCast]

private theorem step8 (w : World) (s : Store) (child : Val) (held : s 2 = child) :
    advance w bb8 s = some (61,((s.set 88 (.bool false)).set 8 child).set 0 (.node "Ok" [child])) := by
  simp [advance,bb8,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set,held]

private theorem step9 (w : World) (s : Store) (child : Val) (held : s 2 = child) :
    advance w bb9 s = some (61,((s.set 88 (.bool false)).set 35 child).set 0 (.node "Ok" [child])) := by
  simp [advance,bb9,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set,held]

private theorem step61 (w : World) (s : Store) (flag : s 88 = .bool false) :
    advance w bb61 s = some (58,s) := by
  simp [advance,bb61,assignAll,Arg.eval,load,locate,sub,put,End.next,truth,flag]

private theorem step58 (w : World) (s : Store) :
    advance w bb58 s = some (59,s.set 88 (.bool false)) := rfl

private theorem repeatDone (w : World) (s : Store) (owner child : Val)
    (flag : s 88 = .bool false) (held : s 0 = .node "Ok" [child]) (state : s parserOwner = owner) :
    Returns w code54657 61 s (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = owner) := by
  refine Returns.back bbAt61 (by decide) (step61 _ _ flag) ?_
  refine Returns.back bbAt58 (by decide) (step58 _ _) ?_
  refine Returns.done bbAt59 rfl rfl ?_
  change s 100 = owner at state
  simp [Store.set,parserOwner,held,state]

/-- The actual repeat body performs its atom call and peeks at EOF or a closing
parenthesis. It refuses quantification in this path, returns the same atom
and correctly follows the non-dropping return branch of the ownership flag.
This is the path needed when composing one balanced group. -/
theorem repeatPlain (invoke : Id → Val → Option (Val × Val)) (layout : Layout)
    (initialOwner nextOwner child : Val) (close : Option Nat)
    (atom : invoke .atom initialOwner = some (.node "Ok" [child],nextOwner))
    (peeked : invoke .peek nextOwner = some (closingLook close,nextOwner)) :
    Returns (world fixed layout invoke) code54657 0 (frame initialOwner)
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = nextOwner) := by
  refine Returns.back bbAt0 (by decide) (step0 _ _ _ initialOwner nextOwner child rfl rfl atom) ?_
  refine Returns.back bbAt1 (by decide) (step1 _ _ _ child ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt2 (by decide) (step2 _ _ _ child ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt4 (by decide) (step4 _ _ _ nextOwner child close ?_ ?_ ?_ peeked) ?_
  · simp [Store.set]
  · simp [Store.set,parserOwner,frame]
  · simp [Store.set,parserOwner]
  cases close with
  | none =>
    refine Returns.back bbAt6 (by decide) (step6none _ _ _ ?_) ?_
    · simp [Store.set]
    refine Returns.back bbAt8 (by decide) (step8 _ _ child ?_) ?_
    · simp [Store.set,parserOwner]
    refine repeatDone _ _ nextOwner child ?_ ?_ ?_
    · simp [Store.set]
    · simp [Store.set]
    · simp [Store.set,parserOwner]
  | some offset =>
    refine Returns.back bbAt6 (by decide) (step6some _ _ _ offset ?_) ?_
    · simp [Store.set]
    refine Returns.back bbAt7 (by decide) (step7 _ _ offset ?_) ?_
    · simp [Store.set]
    refine Returns.back bbAt9 (by decide) (step9 _ _ child ?_) ?_
    · simp [Store.set,parserOwner]
    refine repeatDone _ _ nextOwner child ?_ ?_ ?_
    · simp [Store.set]
    · simp [Store.set]
    · simp [Store.set,parserOwner]

end RegexRel.OneReader.ParserGroup
