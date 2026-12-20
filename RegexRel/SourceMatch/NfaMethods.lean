module

public import RegexRel.SourceMatch.NfaLowering
public import RegexRel.SourceMatch.Graph
public import RegexRel.SourceMatch.EpsilonCost
public import RegexRel.SourceMatch.EdgesTrace
public import RegexRel.SourceMatch.Validator

/-!
# Linking the NFA methods and independent replay

The runtime subject and graph are supplied at the public boundary of
each precompiled method. A failed qualification has no Boolean answer.
The entry check consumes the very same MIR used at interval call sites.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustNfaArena (Resources Nfa NfaWF edgeCount interpret)
open RustNfaSubset (Canonical)
open RustPublicParsedMatch (sourceWord)
open MatchRelC1NfaResource (PlanLayouts)
open MatchRelA4 (Observation Reason)
open MatchRelA4Matches (Methods execute resultOf pinnedMatches)
open NfaPin (Files)

theorem graph_input_representation {rs : Resources} {g : Nfa} {s : String}
    (valid : RustNfaArena.checkNfa rs g = true)
    (plan : PlanLayouts g.states.length (edgeCount g.states)) (bytes : s.utf8ByteSize < 2^63) :
    NfaWF rs g ∧ Graph.Represented g s := by
  have wf := (RustNfaArena.checkNfa_iff rs g).mp valid
  exact ⟨wf, Graph.represent wf plan bytes⟩

namespace NfaPin

/-- Admission is a separate operation. After admission, the graph
methods share the same representation and partition service. -/
def link (files : Files) (f : Service) (mem : Edges.Memory) : Option Methods :=
  (load files).map fun _ => Edges.methods f mem

variable {files : Files} {p : MatchRelA1MirDecode.Lookup} {f : Service} {mem : Edges.Memory}
  {g : Nfa} {slots : Nat}

theorem methods_linked (pin : load files = some p) (valid : Service.Valid f)
    (rep : Edges.Represents mem g) (slots : Nat) :
    link files f mem = some (Edges.methods f mem) ∧
    MatchRelC3Timed.CallsAgree (Edges.methods f mem) g slots := by
  exact ⟨by rw [link, pin]; rfl, Edges.calls_agree (load_iff.mp pin).2.2.2.2 valid rep slots⟩

def validate (files : Files) (f : Service) (mem : Edges.Memory) (g : Nfa) (slots : Nat)
    (s : String) : Option Validator.Trace :=
  (link files f mem).bind fun m => Validator.traced m g slots s

theorem validator_refusal (rejected : load files = none) (s : String) :
    validate files f mem g slots s = none := by
  simp only [validate, link, rejected, Option.map_none, Option.bind_none]

end NfaPin

variable {files : Files} {p : MatchRelA1MirDecode.Lookup} {f : Service} {mem : Edges.Memory}
  {rs : Resources} {g : Nfa} {slots : Nat}

theorem nfa_step_source_exact (pin : NfaPin.load files = some p)
    (valid : Service.Valid f) (rep : Edges.Represents mem g)
    (wf : NfaWF rs g) (room : g.states.length ≤ slots)
    (ids : List Nat) (ch : Scalar) (ordered : Canonical g.states.length ids) :
    ∃ next, ((NfaPin.link files f mem).bind (·.advance g slots ids ch)) = some next ∧
      Canonical g.states.length next ∧ next.Nodup ∧ next.length ≤ g.states.length ∧
      RustNfaStep.represented g next =
        (interpret g wf).toMathlib.stepSet (RustNfaStep.represented g ids) ch ∧
      Edges.acceptCall g next = .ok (next.length-1,decide (g.accept ∈ next)) := by
  obtain ⟨_, _, next, _, _, _, _, _, _, _, _, ran, canon, unique, size, _, meaning, accepted⟩ :=
    Edges.step_trace wf (NfaPin.load_iff.mp pin).2.2.2.2 valid rep room ids ch ordered
  rw [(NfaPin.methods_linked pin valid rep slots).1]
  exact ⟨next, ran, canon, unique, size, meaning, accepted⟩

/-- The independent replay uses its own start and advances from the
original string, even if the timed loop has already run. -/
theorem matches_source_trace (pin : NfaPin.load files = some p)
    (valid : Service.Valid f) (rep : Edges.Represents mem g)
    (wf : NfaWF rs g) (room : g.states.length ≤ slots) (s : String) :
    ∃! o : Observation,
      NfaPin.validate files f mem g slots s = some (Validator.record s 0 (sourceWord s) o) ∧
      execute pinnedMatches (Edges.methods f mem) g slots (sourceWord s) = some (resultOf 0 o) ∧
      (o.exit.bit = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      (∃ initial, Epsilon.start g slots = some initial ∧ Reason g slots (sourceWord s) initial o) ∧
      Validator.Observed s o := by
  obtain ⟨linked, agree⟩ := NfaPin.methods_linked pin valid rep slots
  obtain ⟨o, ⟨ran, exec, meaning, reason, obs⟩, _⟩ :=
    Validator.exact_trace wf room _ agree s
  have recorded : NfaPin.validate files f mem g slots s = some (Validator.record s 0 (sourceWord s) o) := by
    rw [NfaPin.validate, linked, Option.bind_some, (Validator.execution_record ..).1, ran]
    rfl
  refine ⟨o, ⟨recorded, exec, meaning, reason, obs⟩, ?_⟩
  intro other claim
  exact congrArg Validator.Trace.result (Option.some.inj (claim.1.symm.trans recorded))

end RegexRel.SourceMatch
