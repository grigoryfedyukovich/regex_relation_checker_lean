module

public import RegexRel.MatchRelG3CliEndpointCaptured
public import RegexRel.MatchRelG3ConfigFileControls

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint

open RegexConfig (Backend InnerBackend Orientation Selection Overrides)
open MatchConfig (Job Typed)
open RustNfaArena (Resources)
open MatchRelG3ConfigFile (Services)

/-- The capture targets x86_64 Linux, where the two `usize` CLI fields are
represented by UInt64. These fields are already decoded by Clap. -/
structure Flags where
  alphabet : Option Alphabet := none
  states : Option UInt64 := none
  timeout : Option UInt64 := none
  repetition : Option UInt64 := none
  dot : Option Bool := none
  exit : Option Int32 := none

def Flags.overrides (flags : Flags) : Overrides :=
  ⟨flags.alphabet, flags.states.map UInt64.toNat, flags.timeout.map UInt64.toNat,
    flags.repetition.map UInt64.toNat, flags.dot, flags.exit.map Int32.toInt⟩

theorem mapped_bound (f : A → B) (value : Option A) (p : B → Prop)
    (bounded : ∀ a, p (f a)) : ∀ x, value.map f = some x → p x := by
  cases value with
  | none => intro x h; contradiction
  | some a => intro x h; exact (Option.some.inj h) ▸ bounded a

theorem unsigned_bound (n : UInt64) : n.toNat ≤ wordMax := by
  have fit := n.toNat_lt
  unfold wordMax
  omega

theorem flags_typed (flags : Flags) : Typed wordMax flags.overrides :=
  ⟨mapped_bound _ flags.states _ unsigned_bound, mapped_bound _ flags.repetition _ unsigned_bound,
    mapped_bound _ flags.timeout _ UInt64.toNat_lt,
    mapped_bound _ flags.exit _ (fun n => ⟨n.le_toInt, n.toInt_lt⟩)⟩

/-- All options here are typed Match options. Selection and CI policy can
still omit values to request the defaults installed by the CLI builder. -/
structure Options where
  explicit : Option String := none
  flags : Flags := {}
  backend : Option Backend := none
  inner : Option InnerBackend := none
  orientation : Option Orientation := none
  rule : Option MatchCLI.Rule := none
  printConfig : Bool := false
  stats : Bool := false
  json : Bool := false

def Options.selection (cfg : Options) : Selection :=
  ⟨cfg.backend.getD defaultSelection.backend, cfg.inner.getD defaultSelection.inner,
    cfg.orientation.getD defaultSelection.orientation⟩

/-- Addressability of already Unicode-decoded native strings. The checked
constructor below manufactures the erased bounds used by the release theorem. -/
structure Input where
  options : Options
  pattern : String
  subject : String
  patternFits : pattern.utf8ByteSize < 2^64
  subjectFits : subject.utf8ByteSize < 2^64

def ofDecoded (opts : Options) (pattern subject : String) : Option Input :=
  if patternFits : pattern.utf8ByteSize < 2^64 then
    if subjectFits : subject.utf8ByteSize < 2^64 then
      some ⟨opts, pattern, subject, patternFits, subjectFits⟩
    else none
  else none

theorem addressable_inputs (opts : Options) (pattern subject : String) :
    (ofDecoded opts pattern subject).isSome = true ↔
      pattern.utf8ByteSize < 2^64 ∧ subject.utf8ByteSize < 2^64 := by
  unfold ofDecoded
  split
  · rename_i hp
    split
    · rename_i hs
      exact ⟨fun _ => ⟨hp, hs⟩, fun _ => rfl⟩
    · rename_i hs
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hs h.2)
  · rename_i hp
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hp h.1)

/-- Arena budgets describe modeled storage availability, separately from the
configured search cap. Only the native index/count width is fixed here. -/
def resources (stateSlots edgeSlots : Nat) : Resources := ⟨stateSlots, edgeSlots, wordMax⟩

def Input.job (input : Input) (services : Services I S) (stateSlots edgeSlots : Nat) : Job :=
  ⟨resources stateSlots edgeSlots, services.typedFiles input.options.explicit, input.options.flags.overrides,
    input.pattern, input.subject, input.options.rule.getD defaultRule,
    input.options.printConfig, input.options.stats⟩

theorem platform (stateSlots edgeSlots : Nat) : 100000 ≤ (resources stateSlots edgeSlots).wordMax := by
  change 100000 ≤ wordMax
  decide

theorem target (stateSlots edgeSlots : Nat) : (resources stateSlots edgeSlots).wordMax < 2^64 := by
  change wordMax < 2^64
  decide

theorem Input.job_typed (input : Input) (services : Services I S) (stateSlots edgeSlots : Nat) :
    Typed (input.job services stateSlots edgeSlots).rs.wordMax
      (input.job services stateSlots edgeSlots).flags :=
  flags_typed input.options.flags

theorem Input.selected_worker (input : Input) :
    (MatchRelG3Dispatch.capturedFactory.backend input.options.selection.backend
      input.options.selection.inner).map
        (fun member => (MatchRelG3Dispatch.capturedMethods.select member).implementation) =
      some (MatchOrient.worker input.options.selection.backend) :=
  MatchRelG3Dispatch.captured_worker ..

theorem Input.selected_invocation (input : Input) :
    MatchRelG3Dispatch.capturedFactory.matchCall input.options.selection input.pattern input.subject =
      some ⟨MatchOrient.select input.options.selection.backend input.options.selection.inner,
        MatchOrient.mode input.options.selection.orientation, input.pattern, input.subject⟩ :=
  MatchRelG3Dispatch.captured_match_fields ..

end RegexRel.MatchRelG3CliEndpoint
