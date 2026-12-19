module

public import RegexRel.MatchRelB2MirShorthandCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirShorthandRefine

open MatchRelA3Charset
open MatchRelB2MirShorthand (Plan)
open RegexSourceLanguage (Policy Diagnostic Escape)
open RustParserStream (peek sourceSpan)
open RustParserLeaves (Failure ReadLeaf)
open RustAstAdapter (Span)

def setOf : Except Diagnostic Escape → Option CharClass
  | .ok (.charSet s) => some s
  | _ => none

theorem dispatch_exact (inside : Bool) (c : Char) :
    MatchRelB2MirShorthandCaptured.captured.model c =
      setOf (MatchRelB2MirEscapeCaptured.captured.dispatch inside c) := by
  rw [MatchRelB2MirShorthandCaptured.captured_operands,
    MatchRelB2MirEscapeCaptured.captured_escape_operands,
    MatchRelB2MirEscape.standard_dispatch]
  unfold RegexSourceLanguage.escape
  split <;> simp_all [Plan.model, Plan.select, MatchRelB2MirShorthand.standard,
    MatchRelB2MirShorthand.ClassCall.logical, setOf]
  all_goals
    split
    · rename_i _ _ impossible
      repeat' (split at impossible <;> simp_all)
    · rfl

theorem captured_dispatch (cfg : Policy) (addr : UInt64)
    (aligned : addr &&& (intervalBox.alignment - 1) = 0) (live : addr ≠ 0)
    (inside : Bool) (c : Char) :
    MatchRelB2MirShorthandCaptured.captured.run cfg (some addr) c =
      .ok ((setOf (MatchRelB2MirEscapeCaptured.captured.dispatch inside c)).map
        (RustCharsetAlphabet.encodeClass cfg.alphabet)) := by
  rw [MatchRelB2MirShorthand.run_exact _ _ _ aligned live, dispatch_exact inside]

structure NativeLeaf where
  value : Char ⊕ List Interval
  span : Span
  next : Nat

def NativeLeaf.encode (cfg : Policy) (x : ReadLeaf) : NativeLeaf :=
  match x.lexical with
  | .literal c => ⟨.inl c, x.span, x.next⟩
  | .charSet s => ⟨.inr (RustCharsetAlphabet.encodeClass cfg.alphabet s), x.span, x.next⟩

/-- At the class-success branch this uses the actual call result vector, and
    propagates each machinery fault. The pre-existing captured escape
    body supplies the other branches, including literal diagnostics. -/
def read (cfg : Policy) (addr : Option UInt64) (inside : Bool) (input : String) (cursor : Nat) :
    Except (Fault ⊕ SetFault) (Except Failure NativeLeaf) := do
  let ordinary := (MatchRelB2MirEscapeCaptured.captured.read cfg inside input cursor).map
    (NativeLeaf.encode cfg)
  match peek input cursor with
  | none => pure ordinary
  | some entry =>
    let ranges ← MatchRelB2MirShorthandCaptured.captured.run cfg addr entry.character
    match ranges with
    | none => pure ordinary
    | some actual => pure (.ok ⟨.inr actual, sourceSpan input (cursor - 1) (cursor + 1), cursor + 1⟩)

theorem native_read_exact (cfg : Policy) (addr : UInt64)
    (aligned : addr &&& (intervalBox.alignment - 1) = 0) (live : addr ≠ 0)
    (inside : Bool) (input : String) (cursor : Nat) :
    read cfg (some addr) inside input cursor =
      .ok ((RustParserLeaves.parseEscape cfg inside input cursor).map (NativeLeaf.encode cfg)) := by
  unfold read
  cases observed : peek input cursor with
  | none => rw [MatchRelB2MirEscapeRefine.captured_read]; rfl
  | some entry =>
    dsimp only
    rw [captured_dispatch cfg addr aligned live inside]
    cases found : MatchRelB2MirEscapeCaptured.captured.dispatch inside entry.character with
    | error _ => rw [MatchRelB2MirEscapeRefine.captured_read]; rfl
    | ok out =>
      cases out with
      | literal _ => rw [MatchRelB2MirEscapeRefine.captured_read]; rfl
      | charSet set =>
        have classified : RegexSourceLanguage.escape inside entry.character = .ok (.charSet set) := by
          rw [MatchRelB2MirEscapeCaptured.captured_escape_operands,
            MatchRelB2MirEscape.standard_dispatch] at found
          exact found
        simp [setOf, RustParserLeaves.parseEscape, observed, classified,
          pure, bind, Except.bind, Except.pure, Except.map, NativeLeaf.encode]

set_option maxRecDepth 10000 in
theorem selector_mutation :
    MatchRelB2MirShorthandCaptured.captured.model 'd' = some digit ∧
    MatchRelB2MirShorthandCaptured.movedDigits.model 'd' = none ∧
    MatchRelB2MirShorthandCaptured.movedDigits.model 'x' = some digit := by
  cbv


end RegexRel.MatchRelB2MirShorthandRefine
