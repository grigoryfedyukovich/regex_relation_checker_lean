import RegexRel.OneReader.RelationDispatchProductExpandLetter

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RelationSearchCapture (productCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem product_source_attempt_facts {q l r cap st parent letter profile o}
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (ran : SourceRelation.Search.attempt profile cap st parent letter = some o) :
    (pAttemptState o).observations = st.observations ∧
    (pAttemptState o).generated = st.generated+1 ∧
    nodeAt (pAttemptState o).store parent = some n := by
  unfold SourceRelation.Search.attempt at ran
  rw [found] at ran
  cases step : RustSearchMachine.step (.product q l r) profile n.key letter with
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

def productAttemptPC : Attempt (.product q l r) → Nat
  | .limit _ => 70
  | _ => 48

theorem productAttempt_between {img q l r svc st cap deadline parent a cfgRest letters s letter}
    (h : ProductExpandFrame q l r st svc cap deadline parent a cfgRest letters s)
    (current : s 88 = .char (RustDebugChar.toChar letter))
    (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (gate : RelationKeys.gate img (.product q l r) = true)
    (cg : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1) (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (profile : RustSearchMachine.Profile (.product q l r))
    (lcap : profile.1.capacity = l.states.length) (rcap : profile.2.capacity = r.states.length)
    (o : Attempt (.product q l r))
    (model : SourceRelation.Search.attempt profile cap st parent letter = some o) :
    Between (proofWorld img (.product q l r) svc) productCode 57 (productAttemptPC o) s
      (ProductExpandFrame q l r (pAttemptState o) svc cap deadline parent a cfgRest letters) := by
  obtain ⟨log,j⟩ := h.common.dropLog
  have ran := productAttempt_preserves (img:=img) (svc:=svc) (product_attempt_frame h current) bound checks lv rv gate cg n found lc rc profile lcap rcap
    h.common.configRef h.common.config log j o (by simpa using model)
  have facts := product_source_attempt_facts n found model
  have reached := ran.post (fun t ⟨state,keep,drop⟩ => by
    refine (⟨product_common_attempt h.common o facts.1 state keep (by obtain ⟨more,eq⟩ := drop; exact ⟨log++more,eq⟩),?_ ,?_⟩ : ProductExpandFrame q l r (pAttemptState o) svc cap deadline parent a cfgRest letters t)
    · exact keep.2.2.2.2.2.2.1.trans h.popped
    · exact keep.2.2.2.2.2.2.2.2.1.trans h.chars)
  cases o with
  | duplicate st' => exact ⟨[58,59,60,61,62,63,64,65,66,68],reached⟩
  | limit st' => exact ⟨[58,59,60,61,62,63,64,65,66,67,69],reached⟩
  | queued id st' => exact ⟨[58,59,60,61,62,63,64,65,66,67,69,73,74,75],reached⟩

end RegexRel.OneReader.RelationSearch
