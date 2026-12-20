module

public import RegexRel.SourceMatch.OrientReplay

/-!
# The configured Match call

All selections share the incoming parse, original graph and validator.
The three workers are parameters here to isolate the wrapper and its
failure edges. OrientBuiltin instantiates them at the source boundary.
-/

@[expose] public section

namespace RegexRel.SourceMatch

open RustNfaArena (Nfa Resources NfaWF edgeCount)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Dispatch (WorkerCalls capturedFactory capturedMethods runConfigured)
open MatchRelG3Orientation (captured forwardCalls)
open MatchRelC1ReverseSeed (cloneLabel routedWF)
open MatchRelC1NfaResource (PlanLayouts)
open MatchOrient (send mode select worker orient receive)
open MatchArena (routedGraph)
open MatchCLI (Request)
open MatchReport (RawResult)
open RegexConfig (Selection)

namespace Orient

/-- One statement for all three orientations of every backend and
abstraction inner. It specifies the result even if a worker returns none. -/
structure Evidence (files : NfaPin.Files) (rs : Resources) (cfg : NativeConfig)
    (pattern s : String) (sel : Selection) (tree : Parsed) (g : Nfa)
    (w : WorkerCalls Request) : Prop where
  valid : NfaWF rs g
  plan : PlanLayouts g.states.length (edgeCount g.states)
  build : Build.Evidence rs pattern tree g
  memory : Storage rs tree g s (mode sel.orientation)
  factory : capturedFactory.matchCall sel pattern s =
    some ⟨select sel.backend sel.inner, mode sel.orientation, pattern, s⟩
  method : (capturedMethods.select (select sel.backend sel.inner)).implementation =
    worker sel.backend
  ready : prepare sel tree g s (cfg.request pattern s) =
    some (frame sel tree g s (cfg.request pattern s))
  wrapper : ∀ prior : Option MatchRelA4BaseReport.Value,
    let m := mode sel.orientation
    let q := cfg.request pattern s
    captured.run (forwardCalls cloneLabel (capturedMethods.dispatch w))
      ⟨m,select sel.backend sel.inner,prior,tree.expr,g,s,q⟩ =
      ((frame sel tree g s q).invoke w).map
        (fun raw => (if m = .auto then none else prior, receive m raw, drops m))
  dispatches :
    let m := mode sel.orientation
    let q := cfg.request pattern s
    dispatch w sel tree g s q =
      (w.invoke (worker sel.backend) (orient m tree.expr) (routedGraph g m) (send m s) q).map
        (receive m)
  restores : ∀ out : RawResult,
    let m := mode sel.orientation
    let q := cfg.request pattern s
    dispatch w sel tree g s q = some out ↔
      ∃ raw, (frame sel tree g s q).invoke w = some raw ∧
        out = {raw with witness := raw.witness.map (send m)} ∧
        (out.witness = some s ↔ raw.witness = some (send m s)) ∧
        (MatchReport.chosen out = some ⟨s,"in_language",s.length⟩ ↔
          raw.code = .found ∧ raw.witness = some (send m s))
  returns : ∀ cell raw cleanup,
    let q := cfg.request pattern s
    runConfigured w cloneLabel sel pattern s tree.expr g q = some (cell,raw,cleanup) →
    cell = none ∧ cleanup = drops (mode sel.orientation) ∧
    dispatch w sel tree g s q = some raw ∧
    ∀ encode : Unit → MatchRelA4BaseReport.Value,
      getters (select sel.backend sel.inner) (mode sel.orientation) (cell.map encode) q =
        MatchRelG3Measured.metadata sel q
  aliases : ∀ other : RegexConfig.InnerBackend,
    let q := cfg.request pattern s
    let alternative := {sel with inner := other}
    dispatch w alternative tree g s q = dispatch w sel tree g s q ∧ runtime alternative q = runtime sel q
  check : Validation files rs cfg pattern (frame sel tree g s (cfg.request pattern s))
    (routedWF valid (mode sel.orientation))

end Orient

/-- The caller does not supply a graph, a successful reverse, a worker
result, or a validator answer. The source graph and its addressable
reverse follow from the same parser and builder preflight. -/
theorem oriented_dispatch_preserves_input {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}
    {rs : Resources} {cfg : NativeConfig} {pattern s : String} {tree : Parsed}
    (pin : NfaPin.load files = some p) (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (space : Build.Space rs tree) (bytes : s.utf8ByteSize < 2^63)
    (sel : Selection) (w : WorkerCalls Request) :
    ∃ g, Build.run rs tree = some g ∧ Orient.Evidence files rs cfg pattern s sel tree g w := by
  obtain ⟨g,built,wf,plan,language,ev⟩ := from_expr_source_graph (cfg := cfg) machine parsed space
  let q := cfg.request pattern s
  refine ⟨g,built,wf,plan,ev,Orient.storage wf ev plan bytes _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact MatchRelG3Dispatch.captured_match_fields ..
  · rw [MatchRelG3Dispatch.method_implementation, MatchOrient.selection]
  · exact Orient.prepare_exact _ _ _ _ _ wf
  · exact fun prior => Orient.wrapper_state prior w sel tree g s q wf
  · exact Orient.dispatch_exact w sel tree g s q wf
  · exact Orient.result w sel tree g s q wf
  · exact fun _ _ _ ok => Orient.after_dispatch w sel tree g s q wf ok
  · exact fun other => ⟨Orient.dispatch_inner w sel other tree g s q, Orient.runtime_inner sel other q⟩
  · exact Orient.validation (cfg := cfg) pin wf parsed language sel s q

end RegexRel.SourceMatch
