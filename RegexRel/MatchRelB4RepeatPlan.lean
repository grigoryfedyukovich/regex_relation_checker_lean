module

public import RegexRel.MatchRelB2BracedDigits
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelB4

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds parseBraces parseRepeat quantifier repeated)
open RustParserRecursive (nextChar)
open RustNfaArena (Resources Nfa interpret)
open RustNfaCompile (fromExpr SourceAdmissible plan)
open RustParserAnchors (eraseAnchors)
open MatchArena (Room Dimensions)

/-- A braced quantifier accepted by the actual repetition parser supplies the
    repetition bounds to the builder. The remaining setup checks are the
    computed slot and index bounds. Every resulting graph implements exactly
    the corresponding bounded or unbounded repeated language. -/
theorem accepted_braced_repeat_plan (policy : Policy) (pattern : String) (cursor ending : Nat)
    (body expr : Expr) (resources : Resources)
    (opening : nextChar pattern cursor = some '{')
    (parsed : parseRepeat policy pattern body cursor = .ok (expr, ending))
    (repeatWidth : policy.maxRepeat ≤ resources.wordMax)
    (subplan : SourceAdmissible resources.wordMax body) :
    ∃ bounds : Bounds, parseBraces policy pattern cursor = .ok bounds ∧
      expr = repeated pattern body bounds ∧ ending = bounds.next ∧
      bounds.hi.getD bounds.lo ≤ policy.maxRepeat ∧
      ((∃ graph, fromExpr resources (eraseAnchors expr) = some graph) ↔ Room resources expr) ∧
      ∀ graph (built : fromExpr resources (eraseAnchors expr) = some graph),
        Dimensions resources.wordMax expr graph ∧
        Dimensions resources.wordMax expr (MatchArena.mirror graph) ∧
        (interpret graph (MatchArena.built built).1).toMathlib.accepts =
          match bounds.hi with
          | none => body.denote ^ bounds.lo * KStar.kstar body.denote
          | some hi => body.denote ^ bounds.lo * (1 + body.denote) ^ (hi - bounds.lo) := by
  have braced : quantifier policy pattern cursor = (parseBraces policy pattern cursor).map some := by
    have observed := opening
    unfold nextChar at observed
    simp only [quantifier, observed]
  obtain unquantified | ⟨bounds, checked, _, shape, cursorExact, ordered, _, meaning⟩ :=
    RustParserRepeat.parse_repeat_contract policy pattern body cursor expr ending parsed
  · rw [braced] at unquantified
    cases actual : parseBraces policy pattern cursor <;> simp [actual, Except.map] at unquantified
  · rw [braced] at checked
    have braceRead : parseBraces policy pattern cursor = .ok bounds := by
      cases actual : parseBraces policy pattern cursor with
      | error refusal => simp [actual, Except.map] at checked
      | ok evaluated =>
        simp [actual, Except.map] at checked
        exact congrArg Except.ok checked
    have configured := (RustParserRepeat.braced_bounds policy pattern cursor bounds braceRead).2
    have fitsCap := configured.1 configured.2
    have fitsWord := fitsCap.trans repeatWidth
    have admitted : SourceAdmissible resources.wordMax expr := by
      rw [shape]
      cases hi : bounds.hi with
      | none =>
        have bound : bounds.lo ≤ resources.wordMax := by simpa [hi] using fitsWord
        simpa [SourceAdmissible, repeated, plan, hi, bound] using subplan
      | some upper =>
        have bound : upper ≤ resources.wordMax := by simpa [hi] using fitsWord
        simpa [SourceAdmissible, repeated, plan, hi, ordered upper hi, bound] using subplan
    refine ⟨bounds, braceRead, shape, cursorExact, fitsCap, ?_, ?_⟩
    · rw [MatchArena.erased_compiles]
      exact ⟨fun fit => fit.2, fun room => ⟨admitted, room⟩⟩
    · intro graph built
      have sound : (interpret graph (MatchArena.built built).1).toMathlib.accepts =
          (eraseAnchors expr).denote := (MatchArena.coherent built).sameLanguage
      exact ⟨(MatchArena.exact_pair built).1, (MatchArena.exact_pair built).2,
        sound.trans ((RustParserAnchors.erasure_denotes expr).trans meaning)⟩

end RegexRel.MatchRelB4
