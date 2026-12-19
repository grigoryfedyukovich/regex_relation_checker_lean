module

public import RegexRel.MatchRelA2Lookup
public import RegexRel.MatchRelA4Replay
public import RegexRel.MatchRelA3Counters
public import RegexRel.MatchSubjectIdentity

@[expose] public section
namespace RegexRel.MatchRelA4

open RustNfaArena RustNfaClosure RustNfaStep MatchRelA1Lookup MatchRelA1Image

/-- Run a supplied structured lookup image *at each edge*. A fault propagates
as failure of the validator. A false comparison skips just that edge. -/
def evalRow (image : RawImage) (slots : Nat) (c : Scalar) :
    List Transition → Worklist → Option Worklist
  | [], pending => some pending
  | e :: es, pending => do
    let hit ← (MatchRelA1Execute.run 7 image e.label.val c).toOption
    if hit then (mark slots e.target pending).bind (evalRow image slots c es)
    else evalRow image slots c es pending

theorem evalRow_eq (slots : Nat) (c : Scalar) (es : List Transition) :
    evalRow lookupImage slots c es = collectRow slots c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext pending
    rw [evalRow, (MatchRelA2Lookup.model_contains_refines e.label c).1, collectRow]
    simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, ih, labelMatches]
    rfl

def evalRows (image : RawImage) (g : Nfa) (slots : Nat) (c : Scalar) :
    List Nat → Worklist → Option Worklist
  | [], pending => some pending
  | id :: ids, pending => do
    let row ← readState g.states id
    let updated ← evalRow image slots c row.transitions pending
    evalRows image g slots c ids updated

def evalMove (image : RawImage) (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :=
  ((evalRows image g slots c ids (initial g.states.length)).map
    (fun work => work.pending.reverse)).bind (RustNfaSubset.closureSubset g slots)

theorem evalMove_eq (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    evalMove lookupImage g slots ids c = step g slots ids c := by
  have rows : evalRows lookupImage g slots c ids = collectRows g slots c ids := by
    induction ids with
    | nil => rfl
    | cons id ids ih =>
      funext pending
      rw [evalRows, collectRows]
      simp only [evalRow_eq, ih]
  rw [evalMove, rows]
  rfl

def evalScan (image : RawImage) (g : Nfa) (slots : Nat) :
    List Scalar → List Nat → Option Observation
  | [], ids => (RustNfaSubset.accepting g ids).map fun b => ⟨.tested b, 0⟩
  | c :: cs, ids => do
    let next ← evalMove image g slots ids c
    if next.isEmpty then return ⟨.emptied, 1⟩
    else (evalScan image g slots cs next).map Observation.tick

def replayImage (image : RawImage) (g : Nfa) (slots : Nat) (w : List Scalar) :=
  (startSubset g slots).bind (evalScan image g slots w)

theorem replayImage_eq (g : Nfa) (slots : Nat) (w : List Scalar) :
    replayImage lookupImage g slots w = validate g slots w := by
  have eq : evalScan lookupImage g slots w = scan g slots w := by
    induction w with
    | nil => rfl
    | cons c cs ih =>
      funext ids
      rw [evalScan, scan, evalMove_eq, ih]
  rw [replayImage, eq, validate]

open RustPublicParsedMatch (sourceWord)

/-- Model-only pilot endpoint. The interpreted interval program runs on the
transition labels. We expose the exact visit reason and both parts of the
original byte sequence. No successful replay or worker decision is assumed. -/
theorem model_validator_refines {rs g slots} (wf : NfaWF rs g) (room : g.states.length ≤ slots)
    (s : String) :
    ∃! o : Observation, replayImage lookupImage g slots (sourceWord s) = some o ∧
      (o.exit.bit = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      (∃ ids, startSubset g slots = some ids ∧ Reason g slots (sourceWord s) ids o) ∧
      o.visits ≤ s.length ∧ o.visits ≤ s.utf8ByteSize ∧
      MatchSubjectIdentity.encode ((sourceWord s).take o.visits) ++
        MatchSubjectIdentity.encode ((sourceWord s).drop o.visits) = RustUtf8Order.bytes s ∧
      (s.utf8ByteSize ≤ MirLocals.maxWord →
        ∀ k : UInt64, k.toNat < o.visits → (k + 1).toNat = k.toNat + 1) := by
  obtain ⟨o, ⟨ran, ans, ids, start, reason⟩, _⟩ :=
    validator_refines_model wf room (sourceWord s)
  have size : (sourceWord s).length ≤ s.utf8ByteSize :=
    MatchRelA3Counters.scalar_count_le_utf8_bytes s
  have eq := (replayImage_eq g slots (sourceWord s)).trans ran
  refine ⟨o, ⟨eq, ans, ⟨ids, start, reason⟩,
    reason.1.trans_eq (MatchSubjectIdentity.source_length s), reason.1.trans size,
    MatchSubjectIdentity.split_at_cursor s _, ?_⟩,
    fun _ h => Option.some.inj (h.1.symm.trans eq)⟩
  intro bytes k live
  exact (MatchRelA3Counters.attempted_increment s k (live.trans_le reason.1) bytes).1

/-- An upper-bound mutation changes the actual result on U+96EA. Changing
the callee instead fails the decode and propagates a failure through replay. -/
theorem mutation_reaches_validator :
    let g := RustNfaStep.Controls.graph
    let w := sourceWord "雪"
    replayImage lookupImage g 3 w = some ⟨.tested true, 1⟩ ∧
    replayImage (changedBlock 6 (.endpoint 6 3 .finish .gt)) g 3 w =
      some ⟨.emptied, 1⟩ ∧
    replayImage (changedBlock 2 (.partition 1 1 3)) g 3 w = none := by
  decide +kernel

end RegexRel.MatchRelA4
