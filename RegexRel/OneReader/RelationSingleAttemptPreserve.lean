import RegexRel.OneReader.RelationSingleAttemptFrame

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RelationSearchCapture (singleCode)
open TimedWorker (NfaChecks graphReserve)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem reachesBoth {w code pcs s P Q} (a : Reaches w code pcs s P) (b : Reaches w code pcs s Q) :
    Reaches w code pcs s (fun t => P t ∧ Q t) := by
  obtain ⟨t,ran,h⟩ := a
  obtain ⟨u,ran',j⟩ := b
  rw [ran] at ran'
  have eq := Option.some.inj ran'
  subst u
  exact ⟨t,ran,h,j⟩

def stableAttempt (s t : Store) : Prop :=
  t 1 = s 1 ∧ t 505 = s 505 ∧ t 2 = s 2 ∧ t 507 = s 507 ∧
  t 3 = s 3 ∧ t 4 = s 4 ∧ t 23 = s 23 ∧ t 58 = s 58 ∧ t 68 = s 68 ∧
  t cursorSlot = s cursorSlot ∧ t clockSlot = s clockSlot

theorem dupStable {g st parent s next log} :
    stableAttempt s (duplicateEnd (g:=g) st s parent next log) := by
  cases h : seen g st.store.visited next <;>
    simp [stableAttempt,duplicateEnd,duplicateDrop,at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,
      Store.set,dropSlot,cursorSlot,clockSlot,h]

theorem limitStable {g st parent s next cap} :
    stableAttempt s (limitEnd (g:=g) st s parent next cap) := by
  cases h : seen g st.store.visited next <;>
    simp [stableAttempt,limitEnd,cap57,length55,at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,
      Store.set,cursorSlot,clockSlot,h]

theorem queueStable {g st parent s next cap c} :
    stableAttempt s (queuedEnd (g:=g) st s parent next cap c) := by
  cases h : seen g st.store.visited next <;>
    simp [stableAttempt,queuedEnd,limitEnd,afterQueue,afterPush,pushFrame,length61,cap57,length55,
      at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,Store.set,cursorSlot,clockSlot,h]

/-- Same source-state refinement, now retaining the entire outer iterator's
read frame and precise duplicate destructor log. -/
theorem singleAttempt_preserved {img g svc st parent c s cap a cfgRest}
    (h : SingleAttemptFrame g st parent c s) (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (profile : RustSearchMachine.Side g) (capacity : profile.capacity = g.states.length)
    (ref : s 2 = .ref 507 []) (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (log : List Val) (j : s dropSlot = .node "Drops" log)
    (o : Attempt (.single g))
    (model : SourceRelation.Search.attempt profile cap st parent (RustDebugChar.ofChar c) = some o) :
    Reaches (proofWorld img (.single g) svc) singleCode (actualAttemptPath o) s
      (fun t => stateMatches g (attemptState o) t ∧ stableAttempt s t ∧ ∃ log', t dropSlot = .node "Drops" log') := by
  apply reachesBoth (singleAttempt_exact h bound checks valid gate cg n found canonical profile capacity ref cfg log j o model)
  unfold SourceRelation.Search.attempt at model
  rw [show nodeAt st.store parent = some n from found] at model
  cases stepped : RustNfaStep.step g g.states.length n.key (RustDebugChar.ofChar c) with
  | none => simp [RustSearchMachine.step,capacity,stepped] at model
  | some next =>
    have look : RustSearchStorage.visitedLookup st.store next = seen g st.store.visited next := rfl
    simp only [RustSearchMachine.step,capacity,stepped,Option.bind_some,Bind.bind] at model
    rw [look] at model
    cases se : seen g st.store.visited next
    · by_cases full : cap ≤ st.store.nodes.length
      · simp [se,full] at model
        subst o
        apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
        apply (limit_store h next se ref cfg full).post
        intro t eq
        subst t
        refine ⟨limitStable,log,?_⟩
        simp [limitEnd,cap57,length55,at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,
          Store.set,dropSlot,se,show s 502 = .node "Drops" log from j]
      · simp [se,full] at model
        subst o
        apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
        apply (queue_store h next se ref cfg full).post
        intro t eq
        subst t
        refine ⟨queueStable,log,?_⟩
        simp [queuedEnd,limitEnd,afterQueue,afterPush,pushFrame,length61,cap57,length55,
          at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,Store.set,dropSlot,se,show s 502 = .node "Drops" log from j]
    · simp [se] at model
      subst o
      apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
      apply (duplicate_store h next se log j).post
      intro t eq
      subst t
      refine ⟨dupStable,log++[.node "Drop" [.ref 83 [],RelationKeys.subset next]],?_⟩
      simp [duplicateEnd,duplicateDrop,Store.set,dropSlot]

end RegexRel.OneReader.RelationSearch
