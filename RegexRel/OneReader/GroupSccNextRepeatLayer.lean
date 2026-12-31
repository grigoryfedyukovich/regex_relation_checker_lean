import RegexRel.OneReader.GroupSccNextConcatModel

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Direct atom call contract in the independent recursive parser layer,
suitable for the *updated* group/leaf dispatcher rather than the old
spine-only fixed interpreter. An atom result is never fabricated here. -/
def AtomLayerRefines (invoke : Invoke) (policy : Policy) (input : String) (config : Val) : Prop :=
  ∀ fuel pos, pos ≤ input.toList.length → 6*(input.toList.length-pos)+3 ≤ fuel →
    match (ParserSites.layer policy input fuel).leaf pos with
    | .ok x => invoke .atom (Owner input pos config) =
        some (.node "Ok" [modelValue x.expr],Owner input x.next config)
    | .error f => ∃ final, invoke .atom (Owner input pos config) =
        some (.node "Err" [Brace.rawError f.report],final)

/-- Full repeat layer result against the old model's atom then repeatAt.
This discharges the previous child span and cursor premises from the
independent parser's proved progress/span invariants; direct atom and
actual cursor callbacks are the only first-party contracts. -/
theorem repeatLayer_checked {img : Array String}
    (gate : repeatHintGate img = true) (braceGate : Brace.syntaxCheck img = true)
    (invoke : Invoke) (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (config : Val) (fuel pos : Nat)
    (atomRef : AtomLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+3 ≤ fuel)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf blocks value final,
      modelRepeatedAnswer input config (layerRepeat policy input fuel pos) value final ∧
      ∀ extra, checkedRepeat img invoke (checkedBraceCallback img policy.maxRepeat nf bf)
        (blocks+extra) (Owner input pos config) = some (value,final) := by
  have atomCall := atomRef fuel pos inside enough
  cases h : (ParserSites.layer policy input fuel).leaf pos with
  | error err =>
    rw [h] at atomCall
    obtain ⟨final,call⟩ := atomCall
    let brace := checkedBraceCallback img policy.maxRepeat 0 0
    have typed := repeatDecoded_atomComplete invoke brace (Owner input pos config) final (.error (Brace.rawError err.report)) call
    obtain ⟨blocks,ran⟩ := repeatDecoded_checked gate invoke brace _ _ _ (repeatTyped_atomError _ _ _ err typed)
    exact ⟨0,0,blocks,.node "Err" [Brace.rawError err.report],final,by simp [layerRepeat,h,bind,Except.bind,modelRepeatedAnswer],ran⟩
  | ok x =>
    rw [h] at atomCall
    have model : RustParserRecursive.atom policy input fuel pos = .ok x := by
      rw [←(ParserSites.layer_eq policy input fuel).1 pos,h]; rfl
    obtain ⟨advance,bounded⟩ := (RustParserRecursive.phases_progress policy input fuel).1 pos x model
    have spanEq := ((RustParserSound.phases_spanned policy input fuel).1 pos x model).1
    have startBound : x.expr.span.start ≤ currentOffset input x.next := by
      rw [spanEq]; exact (span_valid input pos x.next advance.le).1
    have endBound : x.expr.span.stop ≤ currentOffset input x.next := by rw [spanEq]; rfl
    obtain ⟨nf,bf,braceRan⟩ := repeatBraceActual braceGate policy word input x.next config len clen bytes
    let brace := checkedBraceCallback img policy.maxRepeat nf bf
    have services := repeatActualRefines invoke brace policy input config x.next cursor braceRan
    have atomTyped := repeatDecoded_atomComplete invoke brace (Owner input pos config) (Owner input x.next config)
      (.value (modelKind x.expr) x.expr.span.start x.expr.span.stop) atomCall
    obtain ⟨value,final,spec,out⟩ := repeatTyped_oldModel _ policy input config (Owner input pos config) x.expr x.next
      services atomTyped startBound endBound bounded bytes
    obtain ⟨blocks,ran⟩ := repeatDecoded_checked gate invoke brace _ _ _ spec
    exact ⟨nf,bf,blocks,value,final,by simpa [layerRepeat,h,bind,Except.bind] using out,ran⟩

end RegexRel.OneReader.ParserGroup
