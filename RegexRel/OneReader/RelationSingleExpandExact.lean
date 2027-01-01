import RegexRel.OneReader.RelationSingleExpandAttempt

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RustSearchExpand (Result)
open RelationSearchCapture (singleCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def expandState : Result (.single g) → State (.single g)
  | .complete st | .timeout st _ | .limit st _ => st

def expandPC : Result (.single g) → Nat
  | .complete _ => 10
  | .timeout _ _ => 46
  | .limit _ _ => 58

/-- The entire actual repeated character expansion follows the independent
source expansion recursively. Its result is the actual next head, timeout
or state-limit boundary, with preserved configuration, graphs, clocks and
model state. No next-key/representative/branch result is supplied by a
callback. The remaining machine-word bound is explicit. -/
theorem singleExpand_exact {img g svc cap deadline parent a cfgRest}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (profile : RustSearchMachine.Side g) (capacity : profile.capacity = g.states.length)
    (monotone : ∀ i, svc.now 0 ≤ svc.now i)
    (n : Node (.single g)) (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (letters : List Scalar) (st : State (.single g)) (s : Store) (result : Result (.single g))
    (h : SingleExpandFrame g st svc cap deadline parent a cfgRest letters s)
    (found : nodeAt st.store parent = some n)
    (bound : st.generated + letters.length < 2^64)
    (model : SourceRelation.Search.expand profile cap parent deadline (singleObservation svc) letters st = some result) :
    Between (proofWorld img (.single g) svc) singleCode 39 (expandPC result) s
      (SingleCommon g (expandState result) svc cap deadline a cfgRest) := by
  induction letters generalizing st s result with
  | nil =>
    simp [SourceRelation.Search.expand] at model
    subst result
    exact expandEmpty h
  | cons letter letters ih =>
    have pre := expandLetter (img:=img) h (monotone _)
    simp only [SourceRelation.Search.expand] at model
    by_cases late : deadline ≤ singleObservation svc st.observations
    · rw [if_pos late] at model pre
      cases model
      exact pre.post (fun _ t => t.1.common)
    · rw [if_neg late] at model pre
      let polled := RustSearchExpand.poll st
      have pfound : nodeAt polled.store parent = some n := found
      have pbound : polled.generated+1 < 2^64 := by
        have b : st.generated + (letter::letters).length < 2^64 := bound
        simp [List.length_cons] at b
        change st.generated+1 < 2^64
        omega
      cases moved : SourceRelation.Search.attempt profile cap polled parent letter with
      | none => simp [polled,moved] at model
      | some o =>
        have facts := sourceAttemptFacts n pfound moved
        have newBound : (attemptState o).generated + letters.length < 2^64 := by
          rw [facts.2.1]
          have b : st.generated + (letter::letters).length < 2^64 := bound
          simp [List.length_cons] at b
          change st.generated + 1 + letters.length < 2^64
          omega
        have tail := fun t (fr : SingleExpandFrame g polled svc cap deadline parent a cfgRest letters t ∧
            t 72 = .char (RustDebugChar.toChar letter)) =>
          singleAttempt_between (img:=img) fr.1 fr.2 pbound checks valid gate cg n pfound canonical profile capacity o moved
        cases o with
        | duplicate after =>
          simp [polled,moved] at model
          apply pre.then
          intro t fr
          apply (tail t fr).then
          intro u hf
          exact ih after u result hf facts.2.2 newBound model
        | queued id after =>
          simp [polled,moved] at model
          apply pre.then
          intro t fr
          apply (tail t fr).then
          intro u hf
          exact ih after u result hf facts.2.2 newBound model
        | limit after =>
          simp [polled,moved] at model
          subst result
          apply pre.then
          intro t fr
          exact (tail t fr).post (fun _ f => f.common)

end RegexRel.OneReader.RelationSearch
