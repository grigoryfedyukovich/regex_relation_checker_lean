module

public import RegexRel.SourceMatch.Trust.RepeatCaller11
public import RegexRel.SourceMatch.Trust.ClassLivePublicationRun
public import RegexRel.RustParserSound

/-! The successful online atom supplies the actual body and scalar position
to the native braced continuation. Its span and progress follow from that
atom's result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatCaller11

open OnlineCuts (Models Scope Request inspect cursorLayer)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)

theorem Program.native_atom_result_exact {rows : List String} (cert : Program rows)
    (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (fuel start : Nat)
    (atom : Parsed) (arrived : (ParserSites.layer p s.state.input fuel).leaf start = .ok atom)
    (opening : nextChar s.state.input atom.next = some '{') :
    cert.nativeRepeatAt p s.state.input atom.expr atom.next =
      some (OnlineCursorRepeat.repeatAt Repetition.canonical im p s atom.expr atom.next) := by
  have original := ((ParserSites.layer_eq p s.state.input fuel).1 start).symm.trans
    (congrArg ParserSites.forget arrived)
  have advanced := (RustParserRecursive.phases_progress p s.state.input fuel).1 start atom original
  have span := ((RustParserSound.phases_spanned p s.state.input fuel).1 start atom original).1
  exact cert.native_repeat_exact im p s atom.expr start atom.next advanced.1.le span opening

theorem follow_success {α : Type} (room : Nat) (cuts : List Nat) (value received : α)
    (ran : (LiveBudget.follow room cuts ([],.ok value)).2 = .ok received) :
    value = received := by
  induction cuts with
  | nil => exact Except.ok.inj ran
  | cons bytes tail ih =>
    change (LiveBudget.step room bytes (LiveBudget.follow room tail ([],.ok value))).2 = _ at ran
    unfold LiveBudget.step at ran
    split at ran
    · contradiction
    · exact ih ran

/-- An actual successful atom return from the online plan suffices for
the byte-span join and the continuation. A scope that refused the atom
cannot supply this return. -/
theorem Program.native_reached_exact {rows : List String} (cert : Program rows)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (fuel start : Nat) (scope : Scope) (atom : Parsed) (bytes : Nat)
    (arrived : ((cursorLayer im.base.base p s
      (ClassLivePublicationRun.classPlan im p s) fuel).atom start scope).result = .ok (.ok (atom,bytes)))
    (opening : nextChar s.state.input atom.next = some '{') :
    let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
    cert.nativeRepeatAt p s.state.input atom.expr atom.next =
      some (OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s atom.expr atom.next) := by
  let plan := (cursorLayer im.base.base p s (ClassLivePublicationRun.classPlan im p s) fuel).atom start
  let meter := (NestedParserStorage.layer im p s.state.input s fuel).atom start
  have related : Models plan meter :=
    (OnlineCuts.cursor_layer_exact im p s _ (ClassLivePublicationRun.represents im p s) fuel).1 start
  have followed : (LiveBudget.follow scope.room (meter.hold scope.held).cuts ([],.ok meter.output)).2 =
      .ok (.ok (atom,bytes)) := by
    rw [← related scope]
    change (plan scope).result.mapError Request.bytes = _
    change (plan scope).result = .ok (.ok (atom,bytes)) at arrived
    rw [arrived]
    rfl
  have paid := follow_success _ _ _ _ followed
  have leaf : (ParserSites.layer p s.state.input fuel).leaf start = .ok atom := by
    rw [← (NestedParserStorage.layer_result im p s.state.input s fuel).1 start]
    change meter.output.map Prod.fst = _
    rw [paid]
    rfl
  dsimp only
  let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
  have rules := (Repetition.decode_iff.mp cursor.lexical.parser.base.repeated).2.1
  change cert.nativeRepeatAt p s.state.input atom.expr atom.next =
    some (OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s atom.expr atom.next)
  rw [rules]
  exact cert.native_atom_result_exact cursor p s fuel start atom leaf opening

/-- A successful image admission provides the witnessed native execution
for each reached braced caller. -/
theorem decoded_native_repeat (rows : List String) (accepted : check rows = true)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (fuel start : Nat) (scope : Scope) (atom : Parsed) (bytes : Nat)
    (arrived : ((cursorLayer im.base.base p s
      (ClassLivePublicationRun.classPlan im p s) fuel).atom start scope).result = .ok (.ok (atom,bytes)))
    (opening : nextChar s.state.input atom.next = some '{') :
    let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
    ∃ cert, decode rows = some cert ∧
      cert.nativeRepeatAt p s.state.input atom.expr atom.next =
        some (OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s atom.expr atom.next) := by
  cases loaded : decode rows with
  | none => simp [check, loaded] at accepted
  | some cert =>
    exact ⟨cert,rfl,cert.native_reached_exact im p s fuel start scope atom bytes arrived opening⟩

end RegexRel.SourceMatch.Trust.RepeatCaller11
