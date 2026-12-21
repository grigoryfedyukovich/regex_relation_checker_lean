module

public import RegexRel.RelationModel.Endpoint

/-! Boundary checks for a structured evidence record. The caller supplies the
expected request, grammar, graph and artifact binding, and the size and record
counters for its encoding. The payload checker supplies local search semantics. -/

@[expose] public section
namespace RegexRel.RelationEvidence.Schema

open RelationModel (Request)
open RustNfaArena (Nfa)
open RustSearchMachine (Query ProductQuery)

def currentVersion : Nat := 1

structure Grammar where
  revision : Nat
  alphabet : Alphabet
  dotMatchesNewline : Bool
  maxRepeat : Nat
  wordMax : Nat
  deriving DecidableEq

def Grammar.ofPolicy (revision : Nat) (policy : RegexSourceLanguage.Policy) : Grammar :=
  ⟨revision, policy.alphabet, policy.dotMatchesNewline, policy.maxRepeat, policy.wordMax⟩

def Grammar.toPolicy (grammar : Grammar) : RegexSourceLanguage.Policy :=
  ⟨grammar.alphabet, grammar.dotMatchesNewline, grammar.maxRepeat, grammar.wordMax⟩

theorem Grammar.policy_roundtrip (revision : Nat) (policy : RegexSourceLanguage.Policy) :
    (Grammar.ofPolicy revision policy).toPolicy = policy := by
  cases policy
  rfl

/-- Exact identities include all states, edges and endpoints in operand order.
They are compared with the graphs supplied independently to the verifier. -/
inductive GraphBinding where
  | unary (graph : Nfa)
  | product (kind : ProductQuery) (left right : Nfa)
  deriving DecidableEq

def GraphBinding.ofQuery : Query → GraphBinding
  | .single graph => .unary graph
  | .product kind left right => .product kind left right

theorem GraphBinding.ofQuery_injective : Function.Injective GraphBinding.ofQuery := by
  intro left right bound
  cases left <;> cases right <;> simp_all [GraphBinding.ofQuery]

/-- Opaque identifiers from the verifier's trusted artifact configuration. -/
structure PinBinding where
  source : String
  libraryMir : String
  cliMir : String
  deriving DecidableEq

structure Header where
  version : Nat
  request : Request
  grammar : Grammar
  graphs : GraphBinding
  pins : PinBinding
  cap : Nat
  deadline : Nat
  deriving DecidableEq

structure Limits where
  bytes : Nat
  records : Nat

structure Envelope (α : Type) where
  header : Header
  payload : α
  declaredBytes : Nat
  declaredRecords : Nat
  /-- All bytes after the decoded envelope, retained by the transport reader. -/
  trailing : ByteArray

structure Trusted (α : Type) where
  header : Header
  limits : Limits
  /-- The byte count for the chosen encoding of the header and payload. -/
  byteSize : Header → α → Nat
  /-- Counts the records traversed by the local checker. -/
  recordCount : α → Nat

def Bound {α : Type} (trusted : Trusted α) (record : Envelope α) : Prop :=
  record.header = trusted.header ∧
  record.header.version = currentVersion ∧
  record.declaredBytes = trusted.byteSize trusted.header record.payload ∧
  record.declaredBytes ≤ trusted.limits.bytes ∧
  record.declaredRecords = trusted.recordCount record.payload ∧
  record.declaredRecords ≤ trusted.limits.records ∧
  record.trailing.size = 0

instance {α : Type} (trusted : Trusted α) (record : Envelope α) :
    Decidable (Bound trusted record) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def unwrap {α : Type} (trusted : Trusted α) (record : Envelope α) : Option α :=
  if Bound trusted record then some record.payload else none

theorem unwrap_exact {α : Type} (trusted : Trusted α) (record : Envelope α) (payload : α) :
    unwrap trusted record = some payload ↔ Bound trusted record ∧ record.payload = payload := by
  by_cases accepted : Bound trusted record <;> simp [unwrap, accepted]

theorem unwrap_rejected {α : Type} (trusted : Trusted α) (record : Envelope α) :
    unwrap trusted record = none ↔ ¬ Bound trusted record := by
  by_cases accepted : Bound trusted record <;> simp [unwrap, accepted]

theorem unwrap_changed_header {α : Type} {trusted : Trusted α} {record : Envelope α}
    (changed : record.header ≠ trusted.header) : unwrap trusted record = none :=
  (unwrap_rejected trusted record).mpr (fun accepted => changed accepted.1)

def wrap {α : Type} (trusted : Trusted α) (payload : α) : Envelope α :=
  ⟨trusted.header, payload, trusted.byteSize trusted.header payload,
    trusted.recordCount payload, ByteArray.empty⟩

theorem unwrap_wrap_exact {α : Type} (trusted : Trusted α) (payload : α) :
    unwrap trusted (wrap trusted payload) = some payload ↔
      trusted.header.version = currentVersion ∧
      trusted.byteSize trusted.header payload ≤ trusted.limits.bytes ∧
      trusted.recordCount payload ≤ trusted.limits.records := by
  simp [unwrap_exact, Bound, wrap, ByteArray.size_empty]

theorem unwrap_wrap {α : Type} (trusted : Trusted α) (payload : α)
    (version : trusted.header.version = currentVersion)
    (bytes : trusted.byteSize trusted.header payload ≤ trusted.limits.bytes)
    (records : trusted.recordCount payload ≤ trusted.limits.records) :
    unwrap trusted (wrap trusted payload) = some payload :=
  (unwrap_wrap_exact trusted payload).mpr ⟨version, bytes, records⟩

namespace Controls

def header : Header :=
  ⟨currentVersion, .empty "", ⟨0, .ascii, false, 1000, 65535⟩,
    .unary ⟨[⟨[], []⟩], 0, 0⟩, ⟨"source", "library", "cli"⟩, 2, 5⟩

/-- The fixture charges ten bytes for the header, one for the option tag and one per record. -/
def trust : Trusted (Option (List UInt8)) :=
  ⟨header, ⟨13, 2⟩, fun _ bytes => 11 + (bytes.getD []).length, fun bytes => (bytes.getD []).length⟩

def epsilon := wrap trust (some [])

theorem epsilon_present : unwrap trust epsilon = some (some []) := by decide +kernel

theorem witness_absent : unwrap trust (wrap trust none) = some none := by decide +kernel

theorem rejects_request :
    unwrap trust {epsilon with header := {header with request := .empty "a"}} = none := by decide +kernel

theorem rejects_grammar :
    unwrap trust {epsilon with header := {header with grammar := {header.grammar with revision := 1}}} =
      none := by decide +kernel

theorem rejects_graph :
    unwrap trust {epsilon with header := {header with graphs := .unary ⟨[⟨[0], []⟩], 0, 0⟩}} =
      none := by decide +kernel

theorem rejects_reversed_product_graphs :
    let left : Nfa := ⟨[⟨[], []⟩], 0, 0⟩
    let right : Nfa := ⟨[⟨[0], []⟩], 0, 0⟩
    let paired := {trust with header := {header with
      request := .pair .inclusion "" "a", graphs := .product .inclusion left right}}
    let evidence := wrap paired (some [])
    unwrap paired {evidence with header := {evidence.header with
      graphs := .product .inclusion right left}} = none := by decide +kernel

theorem rejects_pin :
    unwrap trust {epsilon with header := {header with pins := {header.pins with libraryMir := "altered"}}} =
      none := by decide +kernel

theorem rejects_old_version_even_if_expected :
    let old := {trust with header := {header with version := 0}}
    unwrap old (wrap old (some [])) = none := by decide +kernel

theorem rejects_cap :
    unwrap trust {epsilon with header := {header with cap := 3}} = none := by decide +kernel

theorem rejects_deadline :
    unwrap trust {epsilon with header := {header with deadline := 4}} = none := by decide +kernel

theorem rejects_declared_bytes : unwrap trust {epsilon with declaredBytes := 0} = none := by decide +kernel

theorem rejects_declared_records :
    unwrap trust {epsilon with declaredRecords := 1} = none := by decide +kernel

theorem rejects_bytes_outside_limit :
    let narrow := {trust with limits := {trust.limits with bytes := 10}}
    unwrap narrow epsilon = none := by decide +kernel

theorem rejects_records_outside_limit :
    let narrow := {trust with limits := {trust.limits with records := 1}}
    unwrap narrow (wrap trust (some [0, 1])) = none := by decide +kernel

theorem rejects_trailing :
    unwrap trust {epsilon with trailing := ByteArray.empty.push 0} = none := by decide +kernel

end Controls
end RegexRel.RelationEvidence.Schema
