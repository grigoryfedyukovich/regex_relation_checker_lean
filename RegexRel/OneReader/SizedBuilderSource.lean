import RegexRel.OneReader.SizedBuilderEntry
import RegexRel.SourceMatch.BuildRun
namespace RegexRel.OneReader.SizedBuilderEntry
open RustNfaArena RustNfaCompile SourceMatch.Size
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open BuilderRec BuilderRecRepeat
set_option maxHeartbeats 2000000
/-- Reconnect the new actual size→builder execution to the exact legacy
frontend's graph, for the same parsed tree and resource allowance. No
graph or required-state result is supplied to this execution. -/
theorem source_exact {img : Array String} {tree : Parsed} {r : Resources} {cap sizeFuel B R : Nat}
    (sizeGate : SizeRec.check img = true) (width : cap < SizeRec.word)
    (sizeEnough : 2*sizeOf tree.expr+1 ≤ sizeFuel)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (fit : WordFit r) (eligible : FullTree B R tree.expr)
    (accept : ∀ n, required tree.expr cap = .ok n → SourceAdmissible r.wordMax tree.expr ∧ BuildEnvelope r [] tree.expr) :
    ∃ bodyFuel, ∀ extra,
      run img tree.expr cap (sizeFuel+1) B R (plan r.wordMax tree.expr).depth (bodyFuel+extra) =
        match required tree.expr cap with
        | .error why => some (.error why)
        | .ok _ => (SourceMatch.Build.run r tree).map (fun g => .ok (BuilderEntry.encodeNfa g)) := by
  obtain ⟨fuel,done⟩ := run_model sizeGate width sizeEnough entryGate builderGate fit eligible accept
  refine ⟨fuel,fun extra => ?_⟩
  rw [done extra,SourceMatch.Build.run,SourceMatch.Build.fromExpr_eq]
  rfl
end RegexRel.OneReader.SizedBuilderEntry
