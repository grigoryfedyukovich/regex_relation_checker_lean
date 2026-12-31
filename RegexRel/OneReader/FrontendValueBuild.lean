import RegexRel.OneReader.FrontendValueAdapter
namespace RegexRel.OneReader.FrontendValueAdapter
open SourceMatch.Size RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open BuilderRec BuilderRecRepeat
set_option maxHeartbeats 2000000

/-- The returned value from the actual parser, not a typed model tree,
is the sole expression input. The required-state branch is executed in a
rebased live owner; on explicit refusal the builder is never entered. -/
def runValue (img : Array String) (parsed : Val) (cap sizeFuel B R depth entryFuel : Nat) :
    Option (Except Refusal Val) := do
  let (sizeTree,buildTree) ← adapt 100 [] parsed
  guard (SizeRec.check img && cap < SizeRec.word)
  let s := Store.set (fun _ => .released) 100 sizeTree
  let (count,_) ← SizeRec.invoke (SizeRec.world sizeFuel) SizeRec.requiredCode 2 [.ref 100 [],.nat cap] s
  let result ← SizeRec.decodeOutcome count
  match result with
  | .error why => return .error why
  | .ok _ =>
    (BuilderEntry.runEntry img entryFuel (BuilderEntry.fullCall img B R depth) buildTree).map Except.ok

theorem runValue_eq (img : Array String) (e : Expr) (cap sizeFuel B R depth entryFuel : Nat) :
    runValue img (ParserGroup.modelValue e) cap sizeFuel B R depth entryFuel =
      SizedBuilderEntry.run img e cap sizeFuel B R depth entryFuel := by
  rw [runValue,adapt_exact]
  unfold SizedBuilderEntry.run SizeRec.checkedRequired SizeRec.execute SizeRec.requiredRun
  by_cases h : (SizeRec.check img && decide (cap < SizeRec.word)) = true
  · simp [h,guard,SizeRec.initial,bind,pure,Option.bind_assoc,Option.bind_map,Function.comp_def]
    rfl
  · simp [guard,h,bind,pure]

/-- Exact value-to-value handoff from the parser. No typed graph or
count is supplied to the executable runValue path. -/
theorem source_value_exact {img : Array String} {tree : Parsed} {r : Resources} {cap sizeFuel B R : Nat}
    (sizeGate : SizeRec.check img = true) (width : cap < SizeRec.word)
    (sizeEnough : 2*sizeOf tree.expr+1 ≤ sizeFuel)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (fit : WordFit r) (eligible : FullTree B R tree.expr)
    (accept : ∀ n, required tree.expr cap = .ok n → SourceAdmissible r.wordMax tree.expr ∧ BuildEnvelope r [] tree.expr) :
    ∃ bodyFuel, ∀ extra,
      runValue img (ParserGroup.modelValue tree.expr) cap (sizeFuel+1) B R (plan r.wordMax tree.expr).depth (bodyFuel+extra) =
        match required tree.expr cap with
        | .error why => some (.error why)
        | .ok _ => (SourceMatch.Build.run r tree).map (fun g => .ok (BuilderEntry.encodeNfa g)) := by
  obtain ⟨fuel,done⟩ := SizedBuilderEntry.source_exact sizeGate width sizeEnough entryGate builderGate fit eligible accept
  exact ⟨fuel,fun extra => (runValue_eq img tree.expr cap (sizeFuel+1) B R _ (fuel+extra)).trans (done extra)⟩

end RegexRel.OneReader.FrontendValueAdapter
