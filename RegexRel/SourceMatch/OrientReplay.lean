module

public import RegexRel.SourceMatch.OrientWrapper
public import RegexRel.SourceMatch.PublicRun

/-!
The validation arm reads the source graph and text. Evaluating a second
trace on the directed pair is a proof of equality of truth values. The
real validator does not make the second call. Its stopping positions can
differ under reversal.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RustNfaArena (Nfa Resources NfaWF interpret)
open RustPublicParsedMatch (sourceWord)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig native_parse_sound)
open MatchRelC1ReverseSeed (routedWF subject_route_language)
open MatchRelA4 (Observation)
open MatchOrient (Mode send orient mode)
open MatchArena (routedGraph)
open MatchCLI (Request)
open RegexConfig (Selection)

variable {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {rs : Resources} {g : Nfa} {s : String}

/-- Record the prefix consumed by the independent validator, with its
terminal test or early empty successor. -/
structure Replay (files : NfaPin.Files) (rs : Resources) (g : Nfa) (s : String)
    (o : Observation) : Prop where
  trace : NfaPin.validate files binary (Edges.packed false) g rs.stateSlots s =
    some (Validator.record s 0 (sourceWord s) o)
  observed : Validator.Observed s o
  answer : Report.replay Public.methods rs.stateSlots g s = some o.exit.bit

theorem replay (pin : NfaPin.load files = some p) (wf : NfaWF rs g) (s : String) :
    ∃! o, Replay files rs g s o ∧
      (o.exit.bit = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) := by
  obtain ⟨o, ⟨trace, _, meaning, _, observed⟩, _⟩ :=
    matches_source_trace pin binary_valid (Edges.packed_valid wf false) wf wf.stateSlots s
  refine ⟨o, ⟨⟨trace,observed,?_⟩,meaning⟩,?_⟩
  · simp only [NfaPin.validate, NfaPin.link, pin, Option.map_some, Option.bind_some] at trace
    rw [Report.replay, Public.methods, trace]
    rfl
  · intro other candidate
    exact congrArg Validator.Trace.result (Option.some.inj (candidate.1.trace.symm.trans trace))

structure Validation (files : NfaPin.Files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (f : Frame) (wf : NfaWF rs f.graph) : Prop where
  pair : ∃ original directed,
    Replay files rs f.original f.input original ∧
    Replay files rs f.graph f.subject directed ∧
    original.exit.bit = directed.exit.bit ∧
    (original.exit.bit = true ↔ sourceWord f.subject ∈ f.expr.denote) ∧
    (original.exit.bit = true ↔ sourceWord f.subject ∈ (interpret f.graph wf).toMathlib.accepts) ∧
    (original.exit.bit = true ↔
      sourceWord f.input ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)

/-- Replaying on the original references tests exactly the expression
and the graph supplied to the worker, at its directed input. -/
theorem validation (pin : NfaPin.load files = some p) (wf : NfaWF rs g)
    {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (language : (interpret g wf).toMathlib.accepts =
      RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)
    (sel : Selection) (s : String) (q : Request) :
    Validation files rs cfg pattern (frame sel tree g s q) (routedWF wf (mode sel.orientation)) := by
  let m := mode sel.orientation
  obtain ⟨x, ⟨a,original⟩, _⟩ := replay pin wf s
  obtain ⟨y, ⟨b,directed⟩, _⟩ := replay pin (routedWF wf m) (send m s)
  have graph := original.trans (subject_route_language wf m s).symm
  have same : x.exit.bit = y.exit.bit := by
    have eq := graph.trans directed.symm
    cases h : x.exit.bit <;> cases k : y.exit.bit <;> simp [h,k] at eq ⊢
  rw [language] at original
  refine ⟨x,y,a,b,same,?_,graph,original⟩
  have expr := MatchOrient.expr_language tree.expr m s
  rw [(native_parse_sound cfg pattern tree parsed).2] at expr
  exact original.trans expr.symm

/-- Recover the original operand at the report boundary, independently
of the worker's raw result, counters and supplied witness. -/
theorem validate_original (sel : Selection) (tree : Parsed) (g : Nfa)
    (s : String) (q : Request) (timing : MatchJSON.Measured) (slots : Nat)
    (r : MatchReport.Record) :
    let f := frame sel tree g s q
    Report.validate Public.methods timing f.original slots f.input r =
      MatchRelA4ValidateRefine.checkRecordWithDebug MatchRelG3Diagnostic.debugString
        (Report.replay Public.methods slots) timing.validationMs r g s := rfl

end RegexRel.SourceMatch.Orient
