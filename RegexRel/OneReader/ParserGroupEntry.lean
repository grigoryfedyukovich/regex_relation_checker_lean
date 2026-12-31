import RegexRel.OneReader.ParserGroupInduction
/-! Complete compositional ordinary group path, from the actual entry of
parse_atom. The prefix checks, call dispatch and closing span update all run.
The hypotheses are results of outgoing calls, not a hypothesized atom result.
This is a restricted successful branch for arbitrary offsets, caller input
and inner AST kind, not a completeness claim for parse_atom or the recursive
alternation SCC. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
private def bb0 : Code := { body := [],    last := End.call              (⟨6, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              1 }
private theorem bbAt0 : code56131[0]? = some bb0 := rfl
private def bb1 : Code := { body := [((⟨88, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩))),             ((⟨7, []⟩),              Rhs.make                "{closure@src/parser.rs:295:50: 295:52}"                [Arg.at (⟨88, []⟩)])],    last := End.call              (⟨5, []⟩)              "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>"              [Arg.at (⟨6, []⟩), Arg.at (⟨7, []⟩)]              2 }
private theorem bbAt1 : code56131[1]? = some bb1 := rfl
private def bb2 : Code := { body := [],    last := End.call              (⟨4, []⟩)              "<Result<(usize, char), FrontendError> as Try>::branch"              [Arg.at (⟨5, []⟩)]              3 }
private theorem bbAt2 : code56131[2]? = some bb2 := rfl
private def bb3 : Code := { body := [((⟨8, []⟩), Rhs.disc (⟨4, []⟩))],    last := End.switch              (Arg.at (⟨8, []⟩))              [(0, 5), (1, 6)]              (some 4) }
private theorem bbAt3 : code56131[3]? = some bb3 := rfl
private def bb5 : Code := { body := [((⟨10, []⟩),              Rhs.use                (Arg.at                  (⟨4, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨2, []⟩),              Rhs.use                (Arg.at (⟨10, [Step.field 0]⟩))),             ((⟨3, []⟩),              Rhs.use                (Arg.at (⟨10, [Step.field 1]⟩)))],    last := End.call              (⟨12, []⟩)              "char::methods::<impl char>::len_utf8"              [Arg.at (⟨3, []⟩)]              7 }
private theorem bbAt5 : code56131[5]? = some bb5 := rfl
private def bb7 : Code := { body := [((⟨13, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨2, []⟩))                (Arg.at (⟨12, []⟩)))],    last := End.check              false              (Arg.at (⟨13, [Step.field 1]⟩))              8 }
private theorem bbAt7 : code56131[7]? = some bb7 := rfl
private def bb8 : Code := { body := [((⟨11, []⟩),              Rhs.use                (Arg.at (⟨13, [Step.field 0]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨3, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(40, 17),               (91, 16),               (46, 15),               (92, 14),               (94, 13),               (36, 12),               (42, 11),               (43, 11),               (63, 11),               (123, 11),               (41, 10)]              (some 9) }
private theorem bbAt8 : code56131[8]? = some bb8 := rfl
private def bb17 : Code := { body := [((⟨16, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨15, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨16, []⟩)]              18 }
private theorem bbAt17 : code56131[17]? = some bb17 := rfl
private def bb18 : Code := { body := [((⟨17, []⟩), Rhs.disc (⟨15, []⟩))],    last := End.switch              (Arg.at (⟨17, []⟩))              [(1, 20), (0, 19)]              (some 4) }
private theorem bbAt18 : code56131[18]? = some bb18 := rfl
private def bb19 : Code := { body := [((⟨14, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 22 }
private theorem bbAt19 : code56131[19]? = some bb19 := rfl
private def bb20 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨15, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch (Arg.at (⟨200, []⟩)) [(63, 21)] (some 19) }
private theorem bbAt20 : code56131[20]? = some bb20 := rfl
private def bb22 : Code := { body := [],    last := End.switch (Arg.at (⟨14, []⟩)) [(0, 30)] (some 23) }
private theorem bbAt22 : code56131[22]? = some bb22 := rfl
private theorem step17 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner : Val) (offset : Nat) (c : Char)
    (self : s 1 = .ref parserOwner []) (held : s parserOwner = owner)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat offset,.char c]],owner)) :
    advance (world fixed layout invoke) bb17 s = some (18,
      ((s.set 16 (.ref parserOwner [])).set parserOwner owner).set 15 (.node "Some" [.node "" [.nat offset,.char c]])) := by
  change s 100 = owner at held
  simp [advance,bb17,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    world,identify,transfer,readRef,putRef,Store.set,parserOwner,self,held,peeked]

private theorem step18 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (offset : Nat) (c : Char) (held : s 15 = .node "Some" [.node "" [.nat offset,.char c]]) :
    advance (world fixed layout invoke) bb18 s = some (20,s.set 17 (.nat 1)) := by
  simp [advance,bb18,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held]

private theorem step20 (w : World) (s : Store)
    (offset : Nat) (c : Char) (held : s 15 = .node "Some" [.node "" [.nat offset,.char c]])
    (notPrefix : c.toNat ≠ 63) :
    advance w bb20 s = some (19,s.set 200 (.nat c.toNat)) := by
  exact (ParserGroupCode.charSwitch_advance w s s [] (.at ⟨15,[.variant "Some",.field 0,.field 1]⟩)
    [(63,21)] (some 19) c rfl (by simp [Arg.eval,load,locate,walk,sub,held])).trans (by simp [Ne.symm notPrefix])

private theorem step19 (w : World) (s : Store) :
    advance w bb19 s = some (22,s.set 14 (.bool false)) := rfl

private theorem step22 (w : World) (s : Store) (held : s 14 = .bool false) :
    advance w bb22 s = some (30,s) := by
  simp [advance,bb22,assignAll,Arg.eval,load,locate,sub,put,End.next,truth,held]

/-- The plain group branch checks the next character is not a group-prefix '?'.
All lookahead and recursively computed parser-owner updates are executed by
the same world; the recursive answer's AST kind is unrestricted. -/
theorem groupAfterOpen (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner innerOwner finalOwner kind : Val) (start close childStart childEnd lookOffset : Nat) (look : Char)
    (self : s 1 = .ref parserOwner []) (held : s parserOwner = owner) (opening : s 2 = .nat start)
    (peeked : invoke .peek owner = some (.node "Some" [.node "" [.nat lookOffset,.char look]],owner))
    (notPrefix : look.toNat ≠ 63)
    (inner : invoke .alt owner = some (.node "Ok" [expr kind childStart childEnd],innerOwner))
    (bumped : invoke .bump innerOwner = some (.node "Some" [.node "" [.nat close,.char ')']],finalOwner))
    (fits : close+1 < 2^64) :
    Returns (world fixed layout invoke) code56131 17 s
      (fun t => t 0 = .node "Ok" [expr kind start (close+1)] ∧ t parserOwner = finalOwner) := by
  refine Returns.back bbAt17 (by decide) (step17 invoke layout s owner lookOffset look self held peeked) ?_
  refine Returns.back bbAt18 (by decide) (step18 invoke layout _ lookOffset look ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt20 (by decide) (step20 _ _ lookOffset look ?_ notPrefix) ?_
  · simp [Store.set]
  refine Returns.back bbAt19 (by decide) (step19 _ _) ?_
  refine Returns.back bbAt22 (by decide) (step22 _ _ ?_) ?_
  · simp [Store.set]
  refine groupWrap invoke layout _ owner innerOwner finalOwner kind start close childStart childEnd ?_ ?_ ?_ inner bumped fits
  · simp [Store.set,parserOwner,self]
  · simp [Store.set,parserOwner]
  · simp [Store.set,parserOwner,opening]

private theorem step0 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner nextOwner : Val) (start : Nat) (self : s 1 = .ref parserOwner [])
    (held : s parserOwner = owner)
    (opened : invoke .bump owner = some (.node "Some" [.node "" [.nat start,.char '(']],nextOwner)) :
    advance (world fixed layout invoke) bb0 s = some (1,(s.set parserOwner nextOwner).set 6
      (.node "Some" [.node "" [.nat start,.char '(']])) := by
  simp [advance,bb0,assignAll,Arg.eval,load,store,locate,sub,put,End.next,world,identify,
    transfer,readRef,putRef,self,held,opened]

private theorem step1 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (input chars config : Val) (pos start : Nat) (self : s 1 = .ref parserOwner [])
    (owner : s parserOwner = .node "Parser" [input,chars,.nat pos,config])
    (opened : s 6 = .node "Some" [.node "" [.nat start,.char '(']]) :
    advance (world fixed layout invoke) bb1 s = some (2,
      (((s.set 88 input).set 7 (.node "{closure@src/parser.rs:295:50: 295:52}" [input])).set 5
        (.node "Ok" [.node "" [.nat start,.char '(']]))) := by
  change s 100 = .node "Parser" [input,chars,.nat pos,config] at owner
  simp [advance,bb1,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    world,identify,service,Store.set,parserOwner,self,owner,opened]

private theorem step2 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (start : Nat) (opened : s 5 = .node "Ok" [.node "" [.nat start,.char '(']]) :
    advance (world fixed layout invoke) bb2 s = some (3,s.set 4
      (.node "Continue" [.node "" [.nat start,.char '(']])) := by
  simp [advance,bb2,assignAll,Arg.eval,load,store,locate,sub,put,End.next,world,identify,service,opened]

private theorem step3 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (start : Nat) (held : s 4 = .node "Continue" [.node "" [.nat start,.char '(']]) :
    advance (world fixed layout invoke) bb3 s = some (5,s.set 8 (.nat 0)) := by
  simp [advance,bb3,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held]

private theorem step5 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (start : Nat) (held : s 4 = .node "Continue" [.node "" [.nat start,.char '(']]) :
    advance (world fixed layout invoke) bb5 s = some (7,
      (((s.set 10 (.node "" [.nat start,.char '('])).set 2 (.nat start)).set 3 (.char '(')).set 12 (.nat 1)) := by
  simp [advance,bb5,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,identify,service,held]
  rfl

private theorem addOne (i : Nat) (fits : i+1 < 2^64) :
    wordBinary "AddWithOverflow" 64 i 1 =
      some (.node "" [.nat (i+1),.bool false]) := by
  change i+1 < 18446744073709551616 at fits
  have small : i < 18446744073709551616 := by omega
  simp [wordBinary,small,Nat.not_le_of_gt fits,Nat.mod_eq_of_lt fits]

private theorem step7 (w : World) (s : Store)
    (start : Nat) (held : s 2 = .nat start) (size : s 12 = .nat 1)
    (fits : start+1 < 2^64) :
    advance w bb7 s = some (8,s.set 13 (.node "" [.nat (start+1),.bool false])) := by
  simp [advance,bb7,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,held,size,addOne start fits]

private theorem step8 (w : World) (s : Store)
    (start : Nat) (result : s 13 = .node "" [.nat (start+1),.bool false])
    (char : s 3 = .char '(') :
    advance w bb8 s = some (17,(s.set 11 (.nat (start+1))).set 200 (.nat 40)) := by
  simp [advance,bb8,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
    End.next,truth,result,char,ParserGroupCode.charCast]

/-- The whole successful ordinary-group path of compiled parse_atom.
Only its outgoing calls are hypotheses: opening bump, plain-group
lookahead, recursive alternation and closing bump. It executes all local
control, overflow checks, projections and constructors. -/
theorem groupAtom (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (initialOwner input chars config : Val)
    (cursor start close childStart childEnd lookOffset : Nat)
    (innerOwner finalOwner kind : Val) (look : Char)
    (opened : invoke .bump initialOwner = some (.node "Some" [.node "" [.nat start,.char '(']],
      .node "Parser" [input,chars,.nat cursor,config]))
    (peeked : invoke .peek (.node "Parser" [input,chars,.nat cursor,config]) =
      some (.node "Some" [.node "" [.nat lookOffset,.char look]], .node "Parser" [input,chars,.nat cursor,config]))
    (notPrefix : look.toNat ≠ 63)
    (inner : invoke .alt (.node "Parser" [input,chars,.nat cursor,config]) =
      some (.node "Ok" [expr kind childStart childEnd],innerOwner))
    (bumped : invoke .bump innerOwner = some (.node "Some" [.node "" [.nat close,.char ')']],finalOwner))
    (fitsStart : start+1 < 2^64) (fitsClose : close+1 < 2^64) :
    Returns (world fixed layout invoke) code56131 0 (frame initialOwner)
      (fun t => t 0 = .node "Ok" [expr kind start (close+1)] ∧ t parserOwner = finalOwner) := by
  let owner := Val.node "Parser" [input,chars,.nat cursor,config]
  refine Returns.back bbAt0 (by decide) (step0 _ _ _ initialOwner owner start rfl rfl opened) ?_
  refine Returns.back bbAt1 (by decide) (step1 invoke layout _ input chars config cursor start ?_ ?_ ?_) ?_
  · simp [Store.set,frame,parserOwner]
  · simp [Store.set,frame,parserOwner,owner]
  · simp [Store.set]
  refine Returns.back bbAt2 (by decide) (step2 invoke layout _ start ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt3 (by decide) (step3 invoke layout _ start ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt5 (by decide) (step5 invoke layout _ start ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt7 (by decide) (step7 _ _ start ?_ ?_ fitsStart) ?_
  · simp [Store.set]
  · simp [Store.set]
  refine Returns.back bbAt8 (by decide) (step8 _ _ start ?_ ?_) ?_
  · simp [Store.set]
  · simp [Store.set]
  refine groupAfterOpen invoke layout _ owner innerOwner finalOwner kind start close childStart childEnd lookOffset look
    ?_ ?_ ?_ peeked notPrefix inner bumped fitsClose
  · simp [Store.set,frame,parserOwner]
  · simp [Store.set,frame,parserOwner]
  · simp [Store.set]

end RegexRel.OneReader.ParserGroup
