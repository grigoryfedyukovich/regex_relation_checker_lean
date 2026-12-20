module

public import RegexRel.SourceMatch.EdgesAccept
public import RegexRel.SourceMatch.Epsilon
public import RegexRel.MatchRelC3TimedRefinement

/-!
# Source-level NFA methods after frontend admission

The outer iterator ends at bb9. The owned target vector, in insertion
order, is moved into the vector instantiation of epsilon closure. The
returned vector outlives the local bitmap dropped at bb20. Slot counts
express availability of scratch space and do not model the worker's cap.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustNfaSubset (Canonical)
open RustNfaStep (represented)
open MatchRelA1MirDecode (Lookup)

variable {g : Nfa} {rs : Resources} {src mir : ByteArray} {p : Lookup} {f : Service}
  {mem : Memory}

def step (f : Service) (mem : Memory) (g : Nfa) (slots : Nat) (ids : List Nat) (ch : Scalar) :
    Option (List Nat) :=
  (targets f mem g slots ids ch).bind (Epsilon.close g slots)

def methods (f : Service) (mem : Memory) : MatchRelA4Matches.Methods where
  start := Epsilon.start
  advance := step f mem
  accept := accept

theorem step_eq (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (slots : Nat) (ids : List Nat) (ch : Scalar) :
    step f mem g slots ids ch = RustNfaStep.step g slots ids ch := by
  rw [step, targets_eq bound valid rep, funext (Epsilon.close_eq g slots)]
  rfl

theorem calls_agree (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (slots : Nat) :
    MatchRelC3Timed.CallsAgree (methods f mem) g slots :=
  ⟨Epsilon.start_eq g slots, fun ids ch _ => step_eq bound valid rep slots ids ch, accept_eq g⟩

theorem step_semantics (wf : NfaWF rs g) (bound : Binding.load src mir = some p)
    (valid : Service.Valid f) (rep : Represents mem g) {slots : Nat} (room : g.states.length ≤ slots)
    (ids : List Nat) (ch : Scalar) (canonical : Canonical g.states.length ids) :
    ∃ next, step f mem g slots ids ch = some next ∧ Canonical g.states.length next ∧
      represented g next = (interpret g wf).toMathlib.stepSet (represented g ids) ch := by
  rw [step_eq bound valid rep]
  exact RustNfaStep.step_semantic wf slots room ids ch canonical

end RegexRel.SourceMatch.Edges
