import RegexRel.OneReader.ParserGroupLowered
/-! Parametric one-group composition for the restricted recursive parser world.
The local equations are checked against the exact normalized atom body.
The recursive alt and closing bump hypotheses can be instantiated with
the finite-depth execution from ParserGroup. No hypothesis supplies the
outer AST, and arbitrary inner expression kinds and caller-local values
are supported. This is a conditional successful path lemma, not an
unbounded parser correctness result. -/
namespace RegexRel.OneReader.ParserGroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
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
private def bb30 : Code := { body := [],    last := End.call              (⟨30, []⟩)              "Parser::<'_>::parse_alt"              [Arg.at (⟨1, []⟩)]              31 }
private theorem bbAt30 : code56131[30]? = some bb30 := rfl
private def bb31 : Code := { body := [],    last := End.call              (⟨29, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨30, []⟩)]              32 }
private theorem bbAt31 : code56131[31]? = some bb31 := rfl
private def bb32 : Code := { body := [((⟨31, []⟩), Rhs.disc (⟨29, []⟩))],    last := End.switch              (Arg.at (⟨31, []⟩))              [(0, 33), (1, 34)]              (some 4) }
private theorem bbAt32 : code56131[32]? = some bb32 := rfl
private def bb33 : Code := { body := [((⟨33, []⟩),              Rhs.use                (Arg.at                  (⟨29, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨28, []⟩),              Rhs.use (Arg.at (⟨33, []⟩)))],    last := End.call              (⟨39, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              38 }
private theorem bbAt33 : code56131[33]? = some bb33 := rfl
private def bb38 : Code := { body := [((⟨40, []⟩), Rhs.disc (⟨39, []⟩))],    last := End.switch              (Arg.at (⟨40, []⟩))              [(1, 39), (0, 40)]              (some 4) }
private theorem bbAt38 : code56131[38]? = some bb38 := rfl
private def bb39 : Code := { body := [((⟨37, []⟩),              Rhs.use                (Arg.at                  (⟨39, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨38, []⟩),              Rhs.use                (Arg.at                  (⟨39, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨41, []⟩),              Rhs.op                "Ne"                [Arg.at (⟨38, []⟩), Arg.char ')'])],    last := End.switch (Arg.at (⟨41, []⟩)) [(0, 50)] (some 41) }
private theorem bbAt39 : code56131[39]? = some bb39 := rfl
private def bb50 : Code := { body := [((⟨57, []⟩),              Rhs.use                (Arg.at (⟨28, [Step.field 0]⟩))),             ((⟨60, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨37, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨60, [Step.field 1]⟩))              51 }
private theorem bbAt50 : code56131[50]? = some bb50 := rfl
private def bb51 : Code := { body := [((⟨59, []⟩),              Rhs.use                (Arg.at (⟨60, [Step.field 0]⟩)))],    last := End.call              (⟨58, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨59, []⟩)]              52 }
private theorem bbAt51 : code56131[51]? = some bb51 := rfl
private def bb52 : Code := { body := [],    last := End.call              (⟨56, []⟩)              "Expr::new"              [Arg.at (⟨57, []⟩),               Arg.at (⟨58, []⟩)]              53 }
private theorem bbAt52 : code56131[52]? = some bb52 := rfl
private def bb53 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨56, []⟩)])],    last := End.goto 71 }
private theorem bbAt53 : code56131[53]? = some bb53 := rfl
private def bb71 : Code := { body := [], last := End.ret  }
private theorem bbAt71 : code56131[71]? = some bb71 := rfl
private theorem addOne (i : Nat) (fits : i+1 < 2^64) :
    wordBinary "AddWithOverflow" 64 i 1 =
      some (.node "" [.nat (i+1),.bool false]) := by
  change i+1 < 18446744073709551616 at fits
  have small : i < 18446744073709551616 := by omega
  simp [wordBinary,small,Nat.not_le_of_gt fits,Nat.mod_eq_of_lt fits]

private theorem step50 (w : World) (s : Store)
    (kind : Val) (close childStart childEnd : Nat)
    (held : s 28 = expr kind childStart childEnd) (closing : s 37 = .nat close)
    (fits : close+1 < 2^64) :
    advance w bb50 s = some (51,(s.set 57 kind).set 60 (.node "" [.nat (close+1),.bool false])) := by
  simp [advance,bb50,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,held,closing,expr,span,addOne close fits]

private theorem spanService (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (start stop : Nat) :
    (world fixed layout invoke).call "Span::new" [.nat start,.nat stop] s = some (span start stop,s) := rfl

private theorem exprService (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (kind : Val) (start stop : Nat) :
    (world fixed layout invoke).call "Expr::new" [kind,span start stop] s = some (expr kind start stop,s) := rfl

private theorem step51 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (start stop : Nat) (opening : s 2 = .nat start)
    (endWord : s 60 = .node "" [.nat stop,.bool false]) :
    advance (world fixed layout invoke) bb51 s =
      some (52,(s.set 59 (.nat stop)).set 58 (span start stop)) := by
  simp [advance,bb51,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
    opening,endWord,spanService]

private theorem step52 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (kind : Val) (start stop : Nat) (held : s 57 = kind) (sp : s 58 = span start stop) :
    advance (world fixed layout invoke) bb52 s = some (53,s.set 56 (expr kind start stop)) := by
  simp [advance,bb52,assignAll,Arg.eval,load,store,locate,walk,sub,put,End.next,held,sp,exprService]

private theorem step53 (w : World) (s : Store) (v : Val) (held : s 56 = v) :
    advance w bb53 s = some (71,s.set 0 (.node "Ok" [v])) := by
  simp [advance,bb53,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,held]

/-- The group-close branch replaces only the outer span; arbitrary inner kind
has been produced by the recursive call. The overflow check still runs. -/
theorem groupClose (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (kind : Val) (start close childStart childEnd : Nat)
    (held : s 28 = expr kind childStart childEnd)
    (opening : s 2 = .nat start) (closing : s 37 = .nat close)
    (fits : close+1 < 2^64) :
    Returns (world fixed layout invoke) code56131 50 s
      (fun t => t 0 = .node "Ok" [expr kind start (close+1)] ∧ t parserOwner = s parserOwner) := by
  refine Returns.back bbAt50 (by decide) (step50 _ s kind close childStart childEnd held closing fits) ?_
  refine Returns.back bbAt51 (by decide) (step51 invoke layout _ start (close+1) ?_ ?_) ?_
  · simp [Store.set,opening]
  · simp [Store.set]
  refine Returns.back bbAt52 (by decide) (step52 invoke layout _ kind start (close+1) ?_ ?_) ?_
  · simp [Store.set]
  · simp [Store.set]
  refine Returns.back bbAt53 (by decide) (step53 _ _ (expr kind start (close+1)) ?_) ?_
  · simp [Store.set]
  refine Returns.done bbAt71 rfl rfl ?_
  simp [Store.set,parserOwner]


private theorem groupCloseTo (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (kind finalOwner : Val) (start close childStart childEnd : Nat)
    (held : s 28 = expr kind childStart childEnd)
    (opening : s 2 = .nat start) (closing : s 37 = .nat close)
    (owner : s parserOwner = finalOwner) (fits : close+1 < 2^64) :
    Returns (world fixed layout invoke) code56131 50 s
      (fun t => t 0 = .node "Ok" [expr kind start (close+1)] ∧ t parserOwner = finalOwner) := by
  rw [← owner]
  exact groupClose invoke layout s kind start close childStart childEnd held opening closing fits

private theorem step30 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner nextOwner child : Val) (self : s 1 = .ref parserOwner [])
    (held : s parserOwner = owner)
    (inner : invoke .alt owner = some (.node "Ok" [child], nextOwner)) :
    advance (world fixed layout invoke) bb30 s =
      some (31,(s.set parserOwner nextOwner).set 30 (.node "Ok" [child])) := by
  simp [advance,bb30,assignAll,Arg.eval,load,store,locate,sub,put,End.next,world,identify,
    transfer,readRef,putRef,Store.set,self,held,inner]

private theorem step31 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (v : Val) (child : s 30 = .node "Ok" [v]) :
    advance (world fixed layout invoke) bb31 s = some (32,s.set 29 (.node "Continue" [v])) := by
  simp [advance,bb31,assignAll,Arg.eval,load,store,locate,sub,put,End.next,world,identify,service,child]

private theorem step32 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (child : Val) (held : s 29 = .node "Continue" [child]) :
    advance (world fixed layout invoke) bb32 s = some (33,s.set 31 (.nat 0)) := by
  simp [advance,bb32,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held]

private theorem step33 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner nextOwner child : Val) (close : Nat)
    (self : s 1 = .ref parserOwner []) (held : s parserOwner = owner)
    (result : s 29 = .node "Continue" [child])
    (bumped : invoke .bump owner = some (.node "Some" [.node "" [.nat close,.char ')']],nextOwner)) :
    advance (world fixed layout invoke) bb33 s =
      some (38,(((s.set 33 child).set 28 child).set parserOwner nextOwner).set 39
        (.node "Some" [.node "" [.nat close,.char ')']])) := by
  simp [advance,bb33,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    world,identify,transfer,readRef,putRef,Store.set,parserOwner,self,result,bumped]
  change s 100 = owner at held
  rw [held,bumped]
  rfl

private theorem step38 (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (close : Nat) (held : s 39 = .node "Some" [.node "" [.nat close,.char ')']]) :
    advance (world fixed layout invoke) bb38 s = some (39,s.set 40 (.nat 1)) := by
  simp [advance,bb38,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,world,tags,truth,Store.set,held]

private theorem step39 (w : World) (s : Store)
    (close : Nat) (held : s 39 = .node "Some" [.node "" [.nat close,.char ')']]) :
    advance w bb39 s = some (50,((s.set 37 (.nat close)).set 38 (.char ')')).set 41 (.bool false)) := by
  simp [advance,bb39,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,binaryValue,compareUnsigned,binary,Store.set,held]

/-- Actual group recursion at block 30: call the inner alternation, branch on
its result, consume the closing parenthesis, execute its checked span update.
The callee hypothesis can be discharged from a depth induction. No
assumption mentions the final outer answer. -/
theorem groupWrap (invoke : Id → Val → Option (Val × Val)) (layout : Layout) (s : Store)
    (owner innerOwner finalOwner kind : Val) (start close childStart childEnd : Nat)
    (self : s 1 = .ref parserOwner []) (held : s parserOwner = owner) (opening : s 2 = .nat start)
    (inner : invoke .alt owner = some (.node "Ok" [expr kind childStart childEnd],innerOwner))
    (bumped : invoke .bump innerOwner = some (.node "Some" [.node "" [.nat close,.char ')']],finalOwner))
    (fits : close+1 < 2^64) :
    Returns (world fixed layout invoke) code56131 30 s
      (fun t => t 0 = .node "Ok" [expr kind start (close+1)] ∧ t parserOwner = finalOwner) := by
  let child := expr kind childStart childEnd
  refine Returns.back bbAt30 (by decide) (step30 invoke layout s owner innerOwner child self held inner) ?_
  refine Returns.back bbAt31 (by decide) (step31 invoke layout _ child ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt32 (by decide) (step32 invoke layout _ child ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt33 (by decide) (step33 invoke layout _ innerOwner finalOwner child close ?_ ?_ ?_ bumped) ?_
  · simp [Store.set,parserOwner,self]
  · simp [Store.set,parserOwner]
  · simp [Store.set]
  refine Returns.back bbAt38 (by decide) (step38 invoke layout _ close ?_) ?_
  · simp [Store.set]
  refine Returns.back bbAt39 (by decide) (step39 _ _ close ?_) ?_
  · simp [Store.set]
  refine groupCloseTo invoke layout _ kind finalOwner start close childStart childEnd ?_ ?_ ?_ ?_ fits
  · simp [Store.set,child,parserOwner]
  · simp [Store.set,parserOwner,opening]
  · simp [Store.set]
  · simp [Store.set,parserOwner]

end RegexRel.OneReader.ParserGroup
