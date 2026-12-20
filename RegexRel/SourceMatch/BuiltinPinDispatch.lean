module

public import RegexRel.SourceMatch.BuiltinPinCoverage
public import RegexRel.MatchRelG3DispatchRefine

/-!
# Call references for a configured Match request

Instantiate the method selected by the captured factory. Each referenced
slot is checked against the same caller, program counter, callee and pair
of MIR images as the full call inventory. The lists here are sets of
possible sites in a request, including conditional getters and restoration.
They do not prescribe an execution order or assume that every call is taken.
-/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin.Dispatch

open PublicPin (Body Block Bound)
open Calls (Ref Site)
open RegexConfig (Selection Backend Orientation)
open RustPublicMembership (Implementation)
open MatchRelG3Dispatch (capturedFactory capturedMethods captured_worker)

structure Edge where
  slot : Nat
  src : Ref
  pc : Nat
  dst : Ref

def Edge.check (e : Edge) : Bool :=
  match Calls.sites[e.slot]? with
  | none => false
  | some s => decide (s.source = e.src) && s.pc == e.pc && decide (e.dst ∈ s.callees)

def Edge.Present (f : Files) (e : Edge) : Prop :=
  ∃ (s : Site) (source target : String) (caller callee : Body) (op : Block),
    Calls.sites[e.slot]? = some s ∧ s.source = e.src ∧ s.pc = e.pc ∧ e.dst ∈ s.callees ∧
    e.src.image f = source.toUTF8 ∧ Bound caller (Artifact.rows source) ∧
    caller.first = e.src.line ∧ caller.blocks[e.pc]? = some op ∧ op.terminator = s.term ∧
    e.dst.image f = target.toUTF8 ∧ Bound callee (Artifact.rows target) ∧ callee.first = e.dst.line

theorem Edge.present {f : Files} {p} (pin : load f = some p) {e : Edge} (ok : e.check = true) :
    e.Present f := by
  cases h : Calls.sites[e.slot]? with
  | none => simp [check, h] at ok
  | some s =>
    simp only [check, h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨src, pc⟩, dst⟩ := ok
    obtain ⟨⟨source, caller, op, raw, bound, line, block, term⟩, _, callee⟩ :=
      Calls.resolved pin (List.mem_of_getElem? h)
    obtain ⟨target, other, raw', bound', line'⟩ := callee e.dst dst
    rw [src] at raw line
    rw [pc] at block
    exact ⟨s, source, target, caller, other, op, h, src, pc, dst, raw, bound, line, block,
      term, raw', bound', line'⟩

def method : Implementation → Nat
  | .nfa => 6592
  | .derivative => 38750
  | .antimirov => 27078

def worker : Implementation → Edge
  | .nfa => ⟨0, .pin 6592, 0, .pin 6609⟩
  | .derivative => ⟨459, .pin 38750, 0, .pin 38946⟩
  | .antimirov => ⟨405, .pin 27078, 0, .pin 27274⟩

theorem worker_method (w : Implementation) : (worker w).src = .pin (method w) := by
  cases w <;> rfl

def getters : Backend → Nat × Nat
  | .automata => (7015, 7030)
  | .reversal => (7145, 7159)
  | .minimized => (50501, 50515)
  | .derivatives => (38633, 38648)
  | .antimirov => (26962, 26976)
  | .abstraction => (5218, 5232)
  | .antichain => (23204, 23218)
  | .hkc => (46685, 46699)
  | .portfolio => (58602, 58616)

def metadata (b : Backend) : List Edge :=
  [⟨5, .pin 8599, 0, .pin (getters b).1⟩,
   ⟨6, .pin 8614, 0, .pin (getters b).2⟩,
   ⟨7, .pin 8629, 4, .pin (if b = .reversal then 7173 else 6485)⟩,
   ⟨9, .pin 8703, 2, .pin 6509⟩,
   ⟨10, .pin 8703, 3, .pin (if b = .automata then 7080 else 6526)⟩,
   ⟨11, .pin 8703, 4, .pin 6509⟩,
   ⟨12, .pin 8703, 5, .pin (if b = .automata then 7080 else 6526)⟩,
   ⟨13, .pin 8703, 8, .pin 6509⟩]

def wrapper (m : Orientation) (w : Implementation) : List Edge :=
  match m with
  | .forward => [⟨16, .pin 9032, 5, .pin (method w)⟩]
  | .auto => [⟨15, .pin 9032, 2, .pin 7285⟩, ⟨16, .pin 9032, 5, .pin (method w)⟩]
  | .reversed =>
    [⟨17, .pin 9032, 6, .pin 28116⟩, ⟨18, .pin 9032, 7, .pin 51289⟩,
     ⟨19, .pin 9032, 8, .pin 7452⟩, ⟨20, .pin 9032, 10, .pin (method w)⟩,
     ⟨21, .pin 9032, 11, .pin 7475⟩, ⟨335, .pin 7475, 3, .pin 7452⟩]

def construction : List Edge :=
  [⟨553, .cli 16620, 41, .pin 4705⟩, ⟨554, .cli 16620, 44, .pin 4705⟩,
   ⟨555, .cli 16620, 45, .pin 4705⟩, ⟨556, .cli 16620, 46, .pin 4705⟩,
   ⟨557, .cli 16620, 47, .pin 4705⟩, ⟨558, .cli 16620, 48, .pin 4705⟩,
   ⟨559, .cli 16620, 65, .cli 7230⟩, ⟨560, .cli 16620, 66, .pin 7247⟩,
   ⟨561, .cli 16620, 76, .pin 14920⟩, ⟨31, .pin 14920, 15, .pin 9032⟩,
   ⟨14, .pin 9032, 0, .pin 5613⟩]

def reporting : List Edge :=
  [⟨32, .pin 14920, 16, .pin 15156⟩, ⟨33, .pin 14920, 17, .pin 14671⟩,
   ⟨40, .pin 15872, 4, .pin 8599⟩, ⟨41, .pin 15872, 6, .pin 8614⟩,
   ⟨42, .pin 15872, 8, .pin 8629⟩, ⟨43, .pin 15872, 10, .pin 8672⟩,
   ⟨46, .pin 16017, 0, .pin 8599⟩, ⟨47, .pin 16017, 2, .pin 8614⟩,
   ⟨48, .pin 16017, 4, .pin 8629⟩, ⟨54, .pin 16448, 0, .pin 8703⟩]

def references (s : Selection) : List Edge :=
  let w := MatchOrient.worker s.backend
  construction ++ wrapper s.orientation w ++ [worker w] ++ reporting ++ metadata s.backend

set_option maxRecDepth 8192

theorem fixed : construction.all Edge.check = true ∧ reporting.all Edge.check = true := by
  decide +kernel

theorem metadata_ok (b : Backend) : (metadata b).all Edge.check = true := by
  cases b <;> decide +kernel

theorem wrapper_ok (m : Orientation) (w : Implementation) :
    (wrapper m w).all Edge.check = true := by
  cases m <;> cases w <;> decide +kernel

theorem worker_ok (w : Implementation) : (worker w).check = true := by
  cases w <;> decide +kernel

theorem references_ok (s : Selection) : (references s).all Edge.check = true := by
  simp only [references, List.all_append, List.all_cons, List.all_nil, fixed.1, fixed.2,
    metadata_ok, wrapper_ok, worker_ok, Bool.and_true]

theorem configured {f : Files} {p} (pin : load f = some p) (s : Selection) :
    (capturedFactory.backend s.backend s.inner).map
      (fun b => (capturedMethods.select b).implementation) = some (MatchOrient.worker s.backend) ∧
    ∀ e ∈ references s, e.Present f :=
  ⟨captured_worker _ _, fun _ mem => Edge.present pin (List.all_eq_true.mp (references_ok s) _ mem)⟩

theorem worker_bound {f : Files} {p} (pin : load f = some p) (s : Selection) :
    (worker (MatchOrient.worker s.backend)).Present f := by
  apply Edge.present pin
  exact worker_ok _

theorem inner_irrelevant (s : Selection) (i : RegexConfig.InnerBackend) :
    references {s with inner := i} = references s := rfl

end RegexRel.SourceMatch.BuiltinPin.Dispatch
