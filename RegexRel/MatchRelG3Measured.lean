module

public import RegexRel.MatchRelG3DerivativeDomain
public import RegexRel.MatchRelG3Workers
public import RegexRel.MatchRelB2MirParseRefine
public import RegexRel.MatchRelC2CompileRootRefine
public import RegexRel.MatchRelA4Assumptions

@[expose] public section
namespace RegexRel.MatchRelG3Measured

open MatchRelG3Workers (workers workers_exact factory_composition)
open MatchRelG3Dispatch (WorkerCalls runConfigured)
open MatchRelG3Domain (Receipt Admissible Certified)
open MatchRelG3Linked (Linked)
open MatchRelG3Assemble (Metadata services)
open MatchRelD2MirDerivative (capturedMemo)
open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelA4BaseReport (invocationRuntime runAssumptions pinnedAssumptions)
open RustNfaArena (Resources Nfa)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open MatchConfig (Job Checked startup)
open MatchCLI (Request)
open MatchReport (Record RawResult)
open MatchSource (Samples)
open MatchOrient (Run)
open MatchRelG3Analyze (run captured Calls Cleanup)

structure Hashes where
  derivative : MemoKey → UInt64
  partials : TermKey → UInt64

def methods (h : Hashes) (rs : Resources) (samples : Samples) :=
  workers rs samples (capturedMemo h.derivative) [] h.partials

def metadata : Metadata := fun sel q =>
  let cfg := MatchJSON.settings q.policy q.cap q.deadline
  {invocationRuntime cfg sel.backend (MatchOrient.mode sel.orientation) with
    assumptions := .strings (runAssumptions pinnedAssumptions cfg)}

def frontend (input : String) (q : Request) : Option (Except Empty Parsed) :=
  match MatchRelB2MirCaptured.captured.inner MatchRelB2MirParse.parserSitesAlt q.policy input with
  | .ok tree => some (.ok tree)
  | .error _ => none

def build (rs : Resources) (tree : Parsed) :=
  MatchRelC2Compile.pinnedRoot.execute RustNfaCompile.buildFrom rs (eraseAnchors tree.expr)

def choose (w : WorkerCalls Request) (sel : RegexConfig.Selection) (tree : Parsed) (g : Nfa)
    (s : String) (q : Request) : Option RawResult :=
  (runConfigured w id sel q.pattern s (eraseAnchors tree.expr) g q).map (·.2.1)

abbrev Analyzer := Calls Request RegexConfig.Selection Unit Nat Empty Parsed Nfa RawResult Record
    MatchRelA4ValidateDecode.Error

def assembled (w : WorkerCalls Request) (rs : Resources) (u : Run) : Analyzer :=
  {services w.invoke metadata rs u with parse := frontend, compile := build rs, dispatch := choose w}

/-- Equality holds for all service inputs, even before high-level admission.
The parser still calls the recursive Lean grammar. The root compiler
still calls the checked recursive builder. -/
theorem assembly (w : WorkerCalls Request) (rs : Resources) (u : Run) :
    assembled w rs u = services w.invoke metadata rs u := by
  let m := services w.invoke metadata rs u
  have parse : frontend = m.parse := by
    funext input q
    unfold frontend
    rw [MatchRelB2MirParseRefine.captured_inner]
    rfl
  have buildEq : build rs = m.compile := by
    funext tree
    exact MatchRelC2Compile.pinned_root_refines rs (eraseAnchors tree.expr)
  have dispatch : choose w = m.dispatch := by
    funext sel tree g s q
    exact factory_composition w sel q.pattern s (eraseAnchors tree.expr) g q
  unfold assembled
  rw [parse,buildEq,dispatch]

/-- Running this projection requires no graph, receipt, terminal index,
chosen verdict or preselected elapsed duration from a successful run. -/
def analyze (h : Hashes) (ext : RegexConfig.Error → String) (j : Job)
    (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    Option (Except MatchRelA4ValidateDecode.Error Record × List Cleanup) := do
  let (c,_) ← (startup ext j).toOption
  let w := methods h j.rs samples
  run captured (assembled w j.rs u) (MatchRelG3Analyzed.invocation j c sel)

variable {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt}

theorem service_link (h : Hashes) (ext : RegexConfig.Error → String) (j : Job)
    (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze h ext j sel u samples =
      MatchRelG3Assemble.analyze (methods h j.rs samples).invoke metadata ext j sel u := by
  unfold analyze
  simp only [assembly]
  rfl

theorem analysis_equation (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) :
    analyze h ext j sel u samples =
      if r.analysis.observation.data.total < 2^128 then
        some (.ok r.analysis.observation.data, [.graph,.expression]) else none := by
  have count := (MatchRelA3Counters.scalar_count_le_utf8_bytes j.subject).trans_lt addressable
  rw [show (RustSearchWitness.decode j.subject).length = j.subject.length from
    MatchOrient.send_length .forward j.subject] at count
  have width := MatchRelG3Assemble.request_width platform typed target count cert
  have initial : (capturedMemo h.derivative).Valid [] := by
    intro row member
    cases member
  exact (service_link h ext j sel u samples).trans
    (MatchRelG3Assemble.analyzed platform typed cert width
      (workers_exact j.rs samples _ _ initial h.partials) metadata)

/-- The release receipt remains unique across *all* hash functions,
even when every residual memo lookup lands in one bucket. -/
theorem measured_release (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (ext : RegexConfig.Error → String) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    Admissible ext j ↔ ∃! r, Certified ext j sel u samples r ∧ Linked j r ∧
      ∀ h, analyze h ext j sel u samples =
        if r.analysis.observation.data.total < 2^128 then
          some (.ok r.analysis.observation.data,[.graph,.expression]) else none := by
  constructor
  · intro admitted
    obtain ⟨x,⟨certificate,linked⟩,one⟩ :=
      (MatchRelG3Linked.match_release_linked platform typed ext sel u samples).mp admitted
    exact ⟨x,⟨certificate,linked,analysis_equation platform typed target addressable certificate⟩,
      fun y hy => one y ⟨hy.1,hy.2.1⟩⟩
  · rintro ⟨x,⟨certificate,_,_⟩,_⟩
    exact ⟨x.config,x.header,certificate.1,
      MatchRelG3Domain.receipt_implies_admission platform typed certificate.1 certificate.2.1⟩

end RegexRel.MatchRelG3Measured
