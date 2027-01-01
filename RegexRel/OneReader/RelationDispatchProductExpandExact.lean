import RegexRel.OneReader.RelationDispatchProductExpandAttempt

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RustSearchExpand (Result)
open RelationSearchCapture (productCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def productExpandState : Result (.product q l r) → State (.product q l r)
  | .complete st | .timeout st _ | .limit st _ => st

def productExpandPC : Result (.product q l r) → Nat
  | .complete _ => 11
  | .timeout _ _ => 55
  | .limit _ _ => 70

/-- The entire actual repeated character expansion follows the independent
source expansion recursively. Its result is the actual next head, timeout
or state-limit boundary, with preserved configuration, graphs, clocks and
model state. No next-key/representative/branch result is supplied by a
callback. The remaining machine-word bound is explicit. -/
theorem productExpand_exact {img q l r svc cap deadline parent a cfgRest}
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (gate : RelationKeys.gate img (.product q l r) = true)
    (cg : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (profile : RustSearchMachine.Profile (.product q l r))
    (lcap : profile.1.capacity = l.states.length) (rcap : profile.2.capacity = r.states.length)
    (monotone : ∀ i, svc.now 0 ≤ svc.now i)
    (n : Node (.product q l r)) (lc : RustNfaSubset.Canonical l.states.length n.key.1) (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (letters : List Scalar) (st : State (.product q l r)) (s : Store) (result : Result (.product q l r))
    (h : ProductExpandFrame q l r st svc cap deadline parent a cfgRest letters s)
    (found : nodeAt st.store parent = some n)
    (bound : st.generated + letters.length < 2^64)
    (model : SourceRelation.Search.expand profile cap parent deadline (productObservation svc) letters st = some result) :
    Between (proofWorld img (.product q l r) svc) productCode 48 (productExpandPC result) s
      (ProductCommon q l r (productExpandState result) svc cap deadline a cfgRest) := by
  induction letters generalizing st s result with
  | nil =>
    simp [SourceRelation.Search.expand] at model
    subst result
    exact product_expand_empty h
  | cons letter letters ih =>
    have pre := product_expand_letter (img:=img) h (monotone _)
    simp only [SourceRelation.Search.expand] at model
    by_cases late : deadline ≤ productObservation svc st.observations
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
        have facts := product_source_attempt_facts n pfound moved
        have newBound : (pAttemptState o).generated + letters.length < 2^64 := by
          rw [facts.2.1]
          have b : st.generated + (letter::letters).length < 2^64 := bound
          simp [List.length_cons] at b
          change st.generated + 1 + letters.length < 2^64
          omega
        have tail := fun t (fr : ProductExpandFrame q l r polled svc cap deadline parent a cfgRest letters t ∧
            t 88 = .char (RustDebugChar.toChar letter)) =>
          productAttempt_between (img:=img) fr.1 fr.2 pbound checks lv rv gate cg n pfound lc rc profile lcap rcap o moved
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
