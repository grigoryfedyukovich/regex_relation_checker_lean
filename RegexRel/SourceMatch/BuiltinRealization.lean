module

public import RegexRel.SourceMatch.BuiltinRoutes
public import RegexRel.SourceMatch.BrzoComplete
public import RegexRel.SourceMatch.Anti
public import RegexRel.SourceMatch.BuiltinPinMetadata

/-! For the actual selected analysis, recover the method's input,
the worker's unmodified output and the concrete storage proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open MatchOrient (worker send receive mode orient)
open MatchRelG3NativeModel (Address)
open RustPublicMembership (Implementation)
open MatchArena (routedGraph)

def Realized (files : BuiltinPin.Files) (rs : Resources) (t : Time) (cfg : NativeConfig)
    (impl : Implementation) (e : RustAstAdapter.Expr) (g : Nfa) (s : String)
    (q : Request) (raw : RawResult) : Prop :=
  match impl with
  | .nfa => ∃ report out o,
      NfaEvidence files.publicFiles.nfa binary (Edges.packed false) Public.collisions
        (Public.invocation rs t.worker cfg g s) 32 report out o ∧ out.live.report.raw = raw
  | .derivative => ∀ a : Address, ∃ tr, Brzo.Verified a hashes t.worker e s q tr raw
  | .antimirov => Anti.Complete hashes t.worker e s q ∧ Anti.raw t.worker e s q = raw

theorem realized (pin : BuiltinPin.load files = some p)
    (h : Domain rs t cfg pattern subject) (impl : Implementation)
    (e : RustAstAdapter.Expr) (g : Nfa)
    (env : Platform rs (Public.invocation rs t.worker cfg g subject) 32)
    {s : String} {raw : RawResult}
    (ran : (workers hashes rs t.worker).invoke impl e g subject (cfg.request pattern s) = some raw) :
    Realized files rs t cfg impl e g subject (cfg.request pattern s) raw := by
  cases impl with
  | nfa =>
    obtain ⟨report,out,o,ok,_⟩ := timed_nfa_concrete (BuiltinPin.nfa_bound pin) env Public.collisions false
    have executed := ok.executed
    rw [NfaPin.sourceWorker,(NfaPin.methods_linked (BuiltinPin.nfa_bound pin) binary_valid
      (Edges.packed_valid env.wf false) rs.stateSlots).1,Option.map_some] at executed
    change (Timed.run (Seen.calls Public.collisions) (Edges.methods binary (Edges.packed false))
      (Public.invocation rs t.worker cfg g subject)).toOption.map (·.live.report.raw) = some raw at ran
    rw [Option.some.inj executed] at ran
    exact ⟨report,out,o,ok,Option.some.inj ran⟩
  | derivative =>
    intro a
    have fit : Brzo.Platform t.worker subject (cfg.request pattern s) := by
      refine ⟨h.scalarWidth,cfg.deadline.toNat_lt,?_⟩
      rw [MatchSubjectIdentity.source_length]
      exact h.time.duration
    obtain ⟨tr,y,good⟩ := brzozowski_source_complete a hashes t.worker e subject _ fit
    obtain rfl := Option.some.inj (good.worker.symm.trans ran)
    exact ⟨tr,good⟩
  | antimirov =>
    have good := antimirov_source_complete hashes t.worker e subject (cfg.request pattern s)
      (h.subjectBytes.trans (by decide : 2^63 < 2^64))
    exact ⟨good,Option.some.inj (good.returned.symm.trans ran)⟩

def Realization (files : BuiltinPin.Files) (j : Job) (t : Time) (cfg : NativeConfig)
    (sel : Selection) (r : Receipt) : Prop :=
  let m := mode sel.orientation
  let q := cfg.request j.pattern j.subject
  let e := orient m r.analysis.tree.expr
  let g := routedGraph r.analysis.graph m
  let s := send m j.subject
  (∀ edge ∈ BuiltinPin.Dispatch.references sel, edge.Present files) ∧
  (∀ getter ∈ BuiltinPin.Metadata.getters sel.backend sel.inner q, getter.Present files) ∧
  ∃ raw, (workers hashes j.rs t.worker).invoke (worker sel.backend) e g s q = some raw ∧
    Realized files j.rs t cfg (worker sel.backend) e g s q raw ∧
    receive m raw = r.analysis.raw

theorem Detail.realization (pin : BuiltinPin.load files = some p)
    (d : Detail files ext j t cfg sel r) (h : Domain j.rs t cfg j.pattern j.subject) :
    Realization files j t cfg sel r := by
  have ran := d.worker
  rw [d.oriented.dispatches] at ran
  obtain ⟨raw,called,restored⟩ := Option.map_eq_some_iff.mp ran
  have directed := Orient.directed_domain h (mode sel.orientation)
  obtain ⟨edges,labels,_⟩ := BuiltinPin.Metadata.configured pin sel (cfg.request j.pattern j.subject)
  exact ⟨edges,labels,raw,called,realized pin directed _ _ _ (d.oriented.platform h) called,restored⟩

end RegexRel.SourceMatch.Builtin
