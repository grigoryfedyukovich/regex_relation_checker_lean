module

public import RegexRel.SourceMatch.Trust.Representatives
public import RegexRel.SourceMatch.Trust.Start
public import RegexRel.SourceMatch.Trust.Advance
public import RegexRel.SourceMatch.Trust.Accepting

/-! Same-image admission for the prepared-graph methods. The start and step
plans call the admitted epsilon closure on the same arena they read. The step
plan and representative iterator both use the decoded interval lookup. Rust
allocation, addressed vector access, iterator and sort contracts have the
scope of the respective method and representative interpreters. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NfaServices

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa labelAdmitted)
open SourceMatch.Artifact (rows)
open MatchRelA1MirCaptured (captured)
open MatchRelA1MirDecode (Lookup)

structure Certificate (mir : String) where
  start : StartCertificate (rows mir)
  advance : AdvanceCertificate (rows mir)
  accept : Accepting.Certificate (rows mir)
  representatives : Representatives.decode mir = some Representatives.canonical
  outgoing : Representatives.decodeOutgoing mir = some .mapLabels
  closure : Representatives.closureAdmitted mir = true

def decode (mir : String) : Option (Certificate mir) := do
  let source := rows mir
  let start ← certifyStart source
  let step ← certifyAdvance source
  let accept ← Accepting.certify source
  if reps : Representatives.decode mir = some Representatives.canonical then
    if outgoing : Representatives.decodeOutgoing mir = some .mapLabels then
      if closure : Representatives.closureAdmitted mir = true then
        some ⟨start, step, accept, reps, outgoing, closure⟩
      else none
    else none
  else none

def start {mir : String} (cert : Certificate mir) (nfa : Nfa) (slots : Nat) :=
  cert.start.program.run
    (fun graph cap seed => Representatives.runClosure mir graph cap (.singleton seed)) nfa slots

def intervalLookup (lookup : Lookup) (label : CheckedSet) (letter : Scalar) : Option Bool :=
  match SourceMatch.Execution.runBody lookup label.val letter with
  | .ok bit => some bit
  | .error _ => none

def calls (mir : String) : AdvanceCalls where
  contains := intervalLookup Representatives.canonical.lookup
  close := fun nfa slots seeds => Representatives.runClosure mir nfa slots (.owned seeds.toArray)

def step {mir : String} (cert : Certificate mir) (nfa : Nfa) (slots : Nat)
    (ids : List Nat) (letter : Scalar) :=
  checkedAdvance cert.advance (calls mir) nfa slots ids letter

def accept {mir : String} (cert : Certificate mir) (nfa : Nfa) (ids : List Nat) :=
  Accepting.method cert.accept nfa ids

theorem start_exact {mir : String} (cert : Certificate mir) (nfa : Nfa) (slots : Nat) :
    start cert nfa slots = RustNfaStep.startSubset nfa slots := by
  rw [start, certified_start_primitive, Representatives.runClosure_exact cert.closure]
  rfl

theorem calls_exact {mir : String} (cert : Certificate mir) : (calls mir).Agree := by
  constructor
  · intro label letter
    change (match SourceMatch.Execution.runBody captured label.val letter with
      | .ok bit => some bit
      | .error _ => none) = some (RustIntervals.test label.val letter)
    rw [Representatives.contains_exact]
    rfl
  · intro nfa slots seeds
    change Representatives.runClosure mir nfa slots (.owned seeds.toArray) = _
    rw [Representatives.runClosure_exact cert.closure]
    simp [Epsilon.Initial.iter]

theorem step_exact {mir : String} (cert : Certificate mir) (nfa : Nfa) (slots : Nat)
    (ids : List Nat) (letter : Scalar) :
    step cert nfa slots ids letter = RustNfaStep.step nfa slots ids letter :=
  checked_advance_eq cert.advance (calls mir) (calls_exact cert) nfa slots ids letter

theorem accept_exact {mir : String} (cert : Certificate mir) (nfa : Nfa) (ids : List Nat)
    (canonicalIds : RustNfaSubset.Canonical nfa.states.length ids) :
    accept cert nfa ids = RustNfaSubset.accepting nfa ids :=
  Accepting.method_agrees cert.accept nfa ids canonicalIds

theorem outgoing_exact {mir : String} (cert : Certificate mir) (nfa : Nfa) (ids : List Nat) :
    Representatives.runOutgoing mir nfa ids = RustNfaOutgoing.outgoing nfa ids :=
  Representatives.runOutgoing_exact cert.outgoing nfa ids

theorem representatives_exact {mir : String} (cert : Certificate mir)
    (labels : List CheckedSet) (admitted : ∀ label ∈ labels, labelAdmitted label = true) :
    Representatives.run mir labels = some (RustNfaRepresentatives.representatives labels) :=
  Representatives.run_exact cert.representatives labels admitted

end RegexRel.SourceMatch.Trust.NfaServices
