module

public import RegexRel.MatchRelG3RawApiCompletion
public import RegexRel.MatchRelB2MirEndpoint
public import RegexRel.MatchRelB2MirFaultSpans
public import RegexRel.MatchRelB2MirSyntaxBudget

/-!
# The pinned parser entry and its return sites

The parser's internal cursor is retained as proof instrumentation.
The outer Result.map_err attaches the default hint only on errors.
A failed complete-input check drops the expression before returning,
whereas a successful check moves that expression out.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirCaptured (captured)
open MatchRelB2MirEndpoint (Address defaultAddress fullAlt)
open MatchRelA4Unsupported (FrontendError rejectionError)
open RustParserRecursive (Parsed)

inductive Exit where
  | grammar (fault : ParserSites.Fault)
  | trailing (fault : ParserSites.Fault)
  | anchor (fault : ParserSites.Fault)
  | accepted (tree : Parsed)

/-- Parser body blocks, including bb22 dropping the partially built expression
and the final drop of the parser at bb20 or bb23. -/
def Exit.blocks : Exit → List Nat
  | .grammar _ => [0,1,2,3,6,23,24]
  | .trailing _ => [0,1,2,3,5,7,8,9,10,11,12,13,14,15,16,22,23,24]
  | .anchor _ => [0,1,2,3,5,7,17,18,19,21,22,23,24]
  | .accepted _ => [0,1,2,3,5,7,17,18,19,20,24]

def Exit.result : Exit → ParserSites.Result Parsed
  | .grammar f | .trailing f | .anchor f => .error f
  | .accepted tree => .ok tree

/-- Body at pin.mir:53732. The trailing input check precedes the
recursive anchor visit, even if both would produce an error. -/
def execute (a : Address) (cfg : NativeConfig) (pattern : String) : Exit :=
  let machine := captured.new pattern cfg.policy
  match fullAlt a machine with
  | .error fault => .grammar fault
  | .ok x =>
    match captured.complete machine x with
    | .error fault => .trailing fault
    | .ok complete =>
      match MatchRelB2MirAnchorWalk.finish captured complete with
      | .error fault => .anchor fault
      | .ok tree => .accepted tree

theorem lowered (a : Address) (cfg : NativeConfig) (pattern : String) :
    (execute a cfg pattern).result = MatchRelB2MirEndpoint.inner cfg.policy pattern a := by
  unfold execute MatchRelB2MirEndpoint.inner MatchRelB2MirAnchorWalk.inner
  dsimp only
  split
  · simp_all only [Exit.result, bind, Except.bind]
  · simp_all only [bind, Except.bind]
    split
    · simp_all only [Exit.result]
    · split <;> simp_all only [Exit.result]

theorem grammar_stages (a : Address) (cfg : NativeConfig) (pattern : String) :
    (execute a cfg pattern).result =
      captured.inner MatchRelB2MirFullParser.fullAlt cfg.policy pattern := by
  rw [lowered, MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirFullParser.full_alt_exact]

theorem execute_exact (a : Address) (cfg : NativeConfig) (pattern : String) :
    (execute a cfg pattern).result = ParserSites.parse cfg.policy pattern := by
  rw [grammar_stages, MatchRelB2MirFullParser.full_alt_exact, MatchRelG3Integrated.grammar,
    MatchRelB2MirParseRefine.captured_inner]

def diagnostic (f : ParserSites.Fault) : FrontendError :=
  MatchRelG3Lift.publicError (captured.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem diagnostic_exact (f : ParserSites.Fault) : diagnostic f = rejectionError f.report := by
  unfold diagnostic MatchRelG3Lift.publicError
  rw [MatchRelB2MirWire.native_hint f]
  simp only [MatchRelB2MirParse.Plan.withDefaultHint, MatchRelB2MirWire.nativeError,
    MatchRelB2MirParse.Error.ofFault]
  by_cases missing : (MatchRelB2MirParse.initialHint f).isNone = true <;>
    simp only [missing,↓reduceIte] <;> cases f.report <;> rfl

/-- Entry at pin.mir:53713. Its error payload uses the reported source
location, which can differ from the cursor at which the parser failed. -/
def run (cfg : NativeConfig) (pattern : String) : Except FrontendError Parsed :=
  (execute defaultAddress cfg pattern).result.mapError diagnostic

theorem run_exact (cfg : NativeConfig) (pattern : String) :
    run cfg pattern = match ParserSites.parse cfg.policy pattern with
      | .ok t => .ok t
      | .error f => .error (rejectionError f.report) := by
  rw [run, execute_exact]
  cases ParserSites.parse cfg.policy pattern with
  | ok _ => rfl
  | error f => exact congrArg Except.error (diagnostic_exact f)

theorem run_ok (cfg : NativeConfig) (pattern : String) (t : Parsed) :
    run cfg pattern = .ok t ↔ ParserSites.parse cfg.policy pattern = .ok t := by
  rw [run_exact]
  cases ParserSites.parse cfg.policy pattern <;> simp

theorem api_parse (cfg : NativeConfig) (pattern subject : String) :
    MatchRelG3Lift.parser MatchRelB2MirClassRefine.classAlt pattern
      (cfg.request pattern subject) = some (run cfg pattern) := by
  rw [MatchRelG3Integrated.parsed, run_exact]
  unfold NativeConfig.request
  dsimp only
  cases ParserSites.parse cfg.policy pattern <;> rfl

end RegexRel.SourceMatch.Parse
