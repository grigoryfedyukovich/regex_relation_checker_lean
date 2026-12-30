import RegexRel.OneReader.GroupSccFrames

/-! Repeat's complete no-quantifier return path for any typed lookahead
that does not start a quantifier. This generalizes the earlier EOF/close
specialization and supports subsequent concat siblings. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
private def repBb0 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.call              (⟨4, []⟩)              "Parser::<'_>::parse_atom"              [Arg.at (⟨1, []⟩)]              1 }
private theorem repAt0 : code54657[0]? = some repBb0 := rfl
private def repBb1 : Code := { body := [],    last := End.call              (⟨3, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨4, []⟩)]              2 }
private theorem repAt1 : code54657[1]? = some repBb1 := rfl
private def repBb2 : Code := { body := [((⟨5, []⟩), Rhs.disc (⟨3, []⟩))],    last := End.switch              (Arg.at (⟨5, []⟩))              [(0, 4), (1, 5)]              (some 3) }
private theorem repAt2 : code54657[2]? = some repBb2 := rfl
private def repBb4 : Code := { body := [((⟨7, []⟩),              Rhs.use                (Arg.at                  (⟨3, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨88, []⟩), Rhs.use (Arg.bool true)),             ((⟨2, []⟩),              Rhs.use (Arg.at (⟨7, []⟩))),             ((⟨12, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨11, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨12, []⟩)]              6 }
private theorem repAt4 : code54657[4]? = some repBb4 := rfl
private def repBb6 : Code := { body := [((⟨13, []⟩), Rhs.disc (⟨11, []⟩))],    last := End.switch              (Arg.at (⟨13, []⟩))              [(1, 7), (0, 8)]              (some 3) }
private theorem repAt6 : code54657[6]? = some repBb6 := rfl
private def repBb7 : Code := { body := [((⟨9, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨10, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨10, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(42, 13), (43, 12), (63, 11), (123, 10)]              (some 9) }
private theorem repAt7 : code54657[7]? = some repBb7 := rfl
private def repBb8 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨8, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨8, []⟩)])],    last := End.goto 61 }
private theorem repAt8 : code54657[8]? = some repBb8 := rfl
private def repBb9 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨35, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨35, []⟩)])],    last := End.goto 61 }
private theorem repAt9 : code54657[9]? = some repBb9 := rfl
private def repBb58 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 59 }
private theorem repAt58 : code54657[58]? = some repBb58 := rfl
private def repBb59 : Code := { body := [], last := End.ret }
private theorem repAt59 : code54657[59]? = some repBb59 := rfl
private def repBb61 : Code := { body := [],    last := End.switch (Arg.at (⟨88, []⟩)) [(0, 58)] (some 60) }
private theorem repAt61 : code54657[61]? = some repBb61 := rfl

macro "repStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      world,identify,transfer,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      Cursor.result,Cursor.entry,ParserGroupCode.charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)

def NoQuantifierLook : Option Entry → Prop
  | none => True
  | some e => 42 ≠ e.character.toNat ∧ 43 ≠ e.character.toNat ∧
      63 ≠ e.character.toNat ∧ 123 ≠ e.character.toNat

/-- This theorem executes the default no-quantifier branch of the real
compiled switch, including its return ownership flag. It admits arbitrary
typed entries, not just the two earlier delimiter examples. -/
theorem repeatAnyPlain (invoke : Invoke) (initial next child : Val)
    (look : Option Entry) (plain : NoQuantifierLook look)
    (atom : invoke .atom initial = some (.node "Ok" [child],next))
    (peeked : invoke .peek next = some (Cursor.result look,next)) :
    Returns (world fixed {} invoke) code54657 0 (frame initial)
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = next ∧ t 88 = .bool false) := by
  repStep repAt0 [repBb0,atom]
  repStep repAt1 [repBb1]
  repStep repAt2 [repBb2]
  repStep repAt4 [repBb4,peeked]
  cases look with
  | none =>
    repStep repAt6 [repBb6]
    repStep repAt8 [repBb8]
    repStep repAt61 [repBb61]
    repStep repAt58 [repBb58]
    refine Returns.done repAt59 rfl rfl ?_
    simp [Store.set,parserOwner,frame]
  | some e =>
    obtain ⟨a,b,c,d⟩ := plain
    repStep repAt6 [repBb6]
    repStep repAt7 [repBb7,a,b,c,d]
    repStep repAt9 [repBb9]
    repStep repAt61 [repBb61]
    repStep repAt58 [repBb58]
    refine Returns.done repAt59 rfl rfl ?_
    simp [Store.set,parserOwner,frame]

/-- Independent model's non-quantifier branch yields the unchanged body
and cursor. -/
theorem repeatAnyPlain_model (policy : RegexSourceLanguage.Policy) (input : String)
    (pos : Nat) (body : RustAstAdapter.Expr) (plain : NoQuantifierLook (peek input pos)) :
    RustParserRepeat.parseRepeat policy input body pos = .ok (body,pos) := by
  cases h : peek input pos with
  | none => simp [RustParserRepeat.parseRepeat,RustParserRepeat.quantifier,h,Except.bind,Except.pure,bind,pure]
  | some e =>
    rw [h] at plain
    obtain ⟨a,b,c,d⟩ := plain
    have a' : e.character ≠ '*' := by intro he; apply a; rw [he]; decide
    have b' : e.character ≠ '+' := by intro he; apply b; rw [he]; decide
    have c' : e.character ≠ '?' := by intro he; apply c; rw [he]; decide
    have d' : e.character ≠ '{' := by intro he; apply d; rw [he]; decide
    unfold RustParserRepeat.parseRepeat RustParserRepeat.quantifier
    simp only [h,Option.map_some]
    split <;> simp_all [Except.bind,Except.pure,bind,pure]

end RegexRel.OneReader.ParserGroup
