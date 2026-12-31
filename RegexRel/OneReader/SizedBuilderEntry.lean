import RegexRel.OneReader.SizeCountCheckedResult
import RegexRel.OneReader.BuilderEntryFull
namespace RegexRel.OneReader.SizedBuilderEntry
open RustNfaArena RustNfaCompile SourceMatch.Size
open RustAstAdapter (Expr)
open BuilderRec BuilderRecRepeat
set_option maxHeartbeats 3000000

/-- Frontend composition on the same typed AST: actually execute the pinned
size wrapper, branch on the decoded result, and only then execute the
pinned from_expr wrapper with the full recursive compiled builder.
Clock, allocation and enclosing report continuations remain external. -/
def run (img : Array String) (e : Expr) (cap sizeFuel B R depth entryFuel : Nat) :
    Option (Except Refusal Val) := do
  let result ← SizeRec.checkedRequired img e cap sizeFuel
  match result with
  | .error why => return .error why
  | .ok _ =>
    (BuilderEntry.runEntry img entryFuel (BuilderEntry.fullCall img B R depth) (encodeFull e)).map Except.ok

/-- No size result or compiled graph is assumed. The preflight implication
is a mathematical resource/acceptance premise for the success branch only;
the error branch stops at the actual checked size result. -/
theorem run_model {img : Array String} {e : Expr} {r : Resources} {cap sizeFuel B R : Nat}
    (sizeGate : SizeRec.check img = true) (width : cap < SizeRec.word)
    (sizeEnough : 2*sizeOf e+1 ≤ sizeFuel)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (fit : WordFit r) (eligible : FullTree B R e)
    (accept : ∀ n, required e cap = .ok n → SourceAdmissible r.wordMax e ∧ BuildEnvelope r [] e) :
    ∃ bodyFuel, ∀ extra,
      run img e cap (sizeFuel+1) B R (plan r.wordMax e).depth (bodyFuel+extra) =
        match required e cap with
        | .error why => some (.error why)
        | .ok _ => (fromExpr r e).map (fun g => .ok (BuilderEntry.encodeNfa g)) := by
  have size := SizeRec.checkedRequired_exact img e cap sizeFuel sizeGate width sizeEnough
  cases result : required e cap with
  | error why => exact ⟨0,fun extra => by simp [run,size,result]⟩
  | ok n =>
    obtain ⟨admitted,envelope⟩ := accept n result
    obtain ⟨bodyFuel,built⟩ := BuilderEntry.fromExprFull_model entryGate builderGate fit eligible admitted envelope
    refine ⟨bodyFuel,fun extra => ?_⟩
    simp [run,size,result,built extra,Option.map_map,Function.comp_def]

end RegexRel.OneReader.SizedBuilderEntry
