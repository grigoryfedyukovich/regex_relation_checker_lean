import RegexRel.OneReader.GroupSccNextParserRoute
import RegexRel.OneReader.FrontendValueBuild
import RegexRel.OneReader.BuilderRecFuel
namespace RegexRel.OneReader.RankedFrontend
open ParserOuter FrontendValueAdapter
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RustNfaArena RustNfaCompile
open RustParserStream
open SourceMatch.Size SourceMatch.Trust
open BuilderRec BuilderRecRepeat
set_option maxHeartbeats 3000000

inductive Result where
  | parserError (diagnostic : Val)
  | sizeError (why : Refusal)
  | built (graph : Val)

/-- Public parser result -> checked size and full actual builder.
The actual parsed value is passed directly across frame layouts. The
parser-error branch does not enter either downstream computation. -/
def run (img : Array String) (pb : PublicParserBudget) (cfg : NativeConfig)
    (input : String) (rest : List Val) (sizeFuel B R depth entryFuel : Nat) : Option Result := do
  let v ← checkedRankedPublic img pb cfg input rest
  match v with
  | .node "Err" [err] => return .parserError err
  | .node "Ok" [expr] =>
    let result ← runValue img expr cfg.cap.toNat sizeFuel B R depth entryFuel
    return match result with
      | .error why => .sizeError why
      | .ok graph => .built graph
  | _ => none

def model (reserve : Parsed → Resources) (cfg : NativeConfig) (input : String) : Option Result :=
  match SourceMatch.Guarded.parse cfg input with
  | .error e => some (.parserError (FrontendErrors.encoded e))
  | .ok t =>
    match required t.expr cfg.cap.toNat with
    | .error why => some (.sizeError why)
    | .ok _ => (SourceMatch.Build.run (reserve t) t).map (fun g => .built (BuilderEntry.encodeNfa g))

/-- All first-party frontend values come from the pinned interpreter.
Only mathematical resource-fit/accepted preflight requirements and
numeric fuel existence occur in the premises; no successful parser,
size result, graph, or child callback is supplied as an input. -/
theorem exact {img : Array String} (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (buildGate : repeatGate img = true) (cfg : NativeConfig) (input : String) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (reserve : Parsed → Resources)
    (resources : ∀ t, SourceMatch.Guarded.parse cfg input = .ok t →
      WordFit (reserve t) ∧
      (∀ n, required t.expr cfg.cap.toNat = .ok n →
        SourceAdmissible (reserve t).wordMax t.expr ∧ BuildEnvelope (reserve t) [] t.expr)) :
    ∃ pb sizeFuel B R depth entryFuel,
      run img pb cfg input rest sizeFuel B R depth entryFuel = model reserve cfg input := by
  obtain ⟨pb,parsed⟩ := checkedRankedPublic_exact parserGate cfg input rest len scalarFits bytes
  cases result : SourceMatch.Guarded.parse cfg input with
  | error e =>
    exact ⟨pb,0,0,0,0,0,by simp [run,model,parsed,result,publicParserValue,errVal]⟩
  | ok t =>
    obtain ⟨fit,accept⟩ := resources t result
    obtain ⟨B,R,eligible⟩ := full_exists t.expr
    let r := reserve t
    let sz := 2*sizeOf t.expr+1
    have width : cfg.cap.toNat < SizeRec.word := by
      change cfg.cap.toNat < 2^64
      exact cfg.cap.toNat_lt
    obtain ⟨bodyFuel,done⟩ := source_value_exact (tree:=t) (r:=r) (cap:=cfg.cap.toNat)
      (sizeFuel:=sz) (B:=B) (R:=R) sizeGate width (by rfl) entryGate buildGate fit eligible accept
    refine ⟨pb,sz+1,B,R,(plan r.wordMax t.expr).depth,bodyFuel,?_⟩
    have built := done 0
    simp only [Nat.add_zero] at built
    simp only [run,parsed,result,publicParserValue,okVal,bind,Option.bind_some,pure,model]
    rw [built]
    cases sized : required t.expr cfg.cap.toNat <;>
      simp [sized,r,Option.map_map,Function.comp_def,Option.bind_map]
    cases SourceMatch.Build.run (reserve t) t <;> rfl

end RegexRel.OneReader.RankedFrontend
