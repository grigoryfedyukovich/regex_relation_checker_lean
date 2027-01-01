import RegexRel.OneReader.RelationSingleExpandLetter

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RelationSearchCapture (singleCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem sourceAttemptFacts {g cap st parent letter profile o}
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (ran : SourceRelation.Search.attempt profile cap st parent letter = some o) :
    (attemptState o).observations = st.observations ∧
    (attemptState o).generated = st.generated+1 ∧
    nodeAt (attemptState o).store parent = some n := by
  unfold SourceRelation.Search.attempt at ran
  rw [found] at ran
  cases step : RustSearchMachine.step (.single g) profile n.key letter with
  | none => simp [step] at ran
  | some next =>
    cases se : RustSearchStorage.visitedLookup st.store next
    · by_cases full : cap ≤ st.store.nodes.length
      · simp [step,se,full] at ran
        subst o
        exact ⟨rfl,rfl,found⟩
      · simp [step,se,full] at ran
        subst o
        have lt : parent < st.store.nodes.length := List.getElem?_eq_some_iff.mp found |>.1
        refine ⟨rfl,rfl,?_⟩
        change (st.store.nodes++[⟨next,some (parent,letter)⟩])[parent]? = some n
        rw [List.getElem?_append_left lt]
        exact found
    · simp [step,se] at ran
      subst o
      exact ⟨rfl,rfl,found⟩

def attemptPC : Attempt (.single g) → Nat
  | .limit _ => 58
  | _ => 39

theorem singleAttempt_between {img g svc st cap deadline parent a cfgRest letters s letter}
    (h : SingleExpandFrame g st svc cap deadline parent a cfgRest letters s)
    (current : s 72 = .char (RustDebugChar.toChar letter))
    (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (profile : RustSearchMachine.Side g) (capacity : profile.capacity = g.states.length)
    (o : Attempt (.single g))
    (model : SourceRelation.Search.attempt profile cap st parent letter = some o) :
    Between (proofWorld img (.single g) svc) singleCode 48 (attemptPC o) s
      (SingleExpandFrame g (attemptState o) svc cap deadline parent a cfgRest letters) := by
  obtain ⟨log,j⟩ := h.common.dropLog
  have r := singleAttempt_preserved (img:=img) (svc:=svc) (attemptFrameFromExpand h current) bound checks valid gate cg n found canonical profile capacity
    h.common.configRef h.common.config log j o (by simpa using model)
  have facts := sourceAttemptFacts n found model
  have reached := r.post (fun t ⟨state,keep,drop⟩ => by
    refine (⟨commonAttempt h.common o facts.1 state keep drop,?_ ,?_⟩ : SingleExpandFrame g (attemptState o) svc cap deadline parent a cfgRest letters t)
    · exact keep.2.2.2.2.2.2.1.trans h.popped
    · exact keep.2.2.2.2.2.2.2.2.1.trans h.chars)
  cases o with
  | duplicate st' => exact ⟨[49,50,51,52,53,54,56],reached⟩
  | limit st' => exact ⟨[49,50,51,52,53,54,55,57],reached⟩
  | queued id st' => exact ⟨[49,50,51,52,53,54,55,57,61,62,63],reached⟩

end RegexRel.OneReader.RelationSearch
