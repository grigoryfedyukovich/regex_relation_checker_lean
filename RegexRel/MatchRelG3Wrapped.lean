module

public import RegexRel.MatchRelG3SinglePass
public import RegexRel.MatchRelG3OrientationRefine

@[expose] public section
namespace RegexRel.MatchRelG3Wrapped

open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa NfaWF)
open RustPublicMembership (Implementation)
open MatchOrient (Mode orient send receive worker)
open MatchReport (RawResult)
open MatchSource (Samples)
open MatchRelG3SinglePass (forward oriented)
open MatchRelG3Orientation (forwardCalls captured captured_forward_dispatch)
open MatchCLI (Request)
open MatchConfig (Job request)
open MatchRelG3Domain (Receipt Certified)
open RustParserAnchors (eraseAnchors)

abbrev Dispatch := Implementation → Expr → Nfa → String → Request → Option RawResult

/-- The per-worker contract is needed only on well-formed graphs and
representable requests, including the oriented operands. -/
def Exact (rs : Resources) (samples : Samples) (dispatch : Dispatch) : Prop :=
  ∀ impl e g s q, NfaWF rs g → s.length < 2^64 → q.cap < 2^64 → q.deadline < 2^64 →
    dispatch impl e g s q = forward rs samples impl e g s q.cap q.deadline

def wrapped (dispatch : Dispatch) (sel : RegexConfig.Selection) (e : Expr) (g : Nfa)
    (s : String) (q : Request) : Option RawResult :=
  (captured.run (forwardCalls id dispatch)
    ⟨MatchOrient.mode sel.orientation,worker sel.backend,(none : Option Unit),e,g,s,q⟩).map (·.2.1)

theorem routed_wf {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (m : Mode) :
    NfaWF rs (MatchArena.routedGraph g m) := by
  cases m with
  | auto | forward => exact wf
  | reversed => exact MatchArena.mirror_wf wf

variable {rs : Resources} {samples : Samples} {dispatch : Dispatch} {g : Nfa}
  {s : String} {q : Request}

theorem wrapped_exact (sel : RegexConfig.Selection) (e : Expr)
    (exactDispatch : Exact rs samples dispatch) (wf : NfaWF rs g)
    (count : s.length < 2^64) (cap : q.cap < 2^64) (duration : q.deadline < 2^64) :
    wrapped dispatch sel e g s q = oriented rs samples (worker sel.backend)
      (MatchOrient.mode sel.orientation) e g s q.cap q.deadline := by
  let m := MatchOrient.mode sel.orientation
  have len : (send m s).length < 2^64 := by
    have eq : (send m s).length = s.length := MatchRelC4.mode_preserves_scalar_length m s
    exact eq ▸ count
  rw [wrapped, captured_forward_dispatch wf id (fun _ => rfl)]
  rw [exactDispatch _ _ _ _ _ (routed_wf wf (MatchOrient.mode sel.orientation)) len cap duration,
    Option.map_map]
  rfl

structure Width (j : Job) (c : MatchConfig.Checked) : Prop where
  length : j.subject.length < 2^64
  states : (request j c).cap < 2^64
  timeout : (request j c).deadline < 2^64

theorem certified_dispatch {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
    {u : MatchOrient.Run} {r : Receipt} (cert : Certified ext j sel u samples r)
    (room : Width j r.config) (exactDispatch : Exact j.rs samples dispatch) :
    wrapped dispatch sel (eraseAnchors r.analysis.tree.expr) r.analysis.graph j.subject
      (request j r.config) = some r.analysis.raw := by
  obtain ⟨ready,_⟩ := cert.2.1.compiled
  exact (wrapped_exact _ _ exactDispatch (MatchArena.built ready.1).1 room.length room.states
    room.timeout).trans (MatchRelG3SinglePass.certified_run cert)

end RegexRel.MatchRelG3Wrapped
