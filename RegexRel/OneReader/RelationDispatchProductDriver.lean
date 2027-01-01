import RegexRel.OneReader.RelationDispatchProductDriverFacts

/-! The original product BFS outer loop to the exact terminal
constructor boundary. Both searches and representatives are executed
in the same checked interpreter world. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery Valid)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt queuePop)
open RustSearchExpand (Ready Result Account)
open RustSearchDriver (Report Stop)
open RustAstAdapter (CheckedSet)
open RelationSearchCapture (productCode)
open TimedWorker (NfaChecks graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def productDriverPC : Stop → Nat
  | .exhausted => 77
  | .timeoutHead _ => 16
  | .found _ => 26
  | .timeoutExpansion _ _ => 55
  | .stateLimit _ _ => 70

structure ProductDriverExit (q : ProductQuery) (l r : Nfa) (svc : Services)
    (profile : RustSearchMachine.Profile (.product q l r)) (cap deadline : Nat) (a : Val) (cfgRest : List Val) (report : Report (.product q l r)) (s : Store) : Prop where
  common : ProductCommon q l r report.after svc cap deadline a cfgRest s
  found : match report.reason with
    | .found word => ∃ id n al ar label,
        nodeAt report.after.store id = some n ∧
        SourceRelation.Search.sourceReconstruct report.after.store id = some word ∧
        RustNfaSubset.accepting l n.key.1 = some al ∧ RustNfaSubset.accepting r n.key.2 = some ar ∧
        RelationClassifier.label q al ar = some label ∧
        s 26 = .nat id ∧ s 46 = .node "Some" [.str label] ∧ Ready profile cap report.after
    | _ => True

/-- Actual outer driver reaches precisely the model's terminal reason,
including the found label and original reconstruction inputs. Bounds on
model fanout and machine-word arithmetic are explicit hypotheses. -/
theorem productDriver_exact {img q l r svc address cap deadline a cfgRest}
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (keyGate : RelationKeys.gate img (.product q l r) = true)
    (cloneGate : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (classGate : RelationClassifier.check img = true)
    (outer : RelationOutgoing.outer.check img = true)
    (inner : RelationOutgoing.inner.check img = true) (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (alphaGate : RelationAlphabet.representativeGate img = true) (ok : RelationAlphabet.AddressOK address)
    (profile : RustSearchMachine.Profile (.product q l r))
    (lcap : profile.1.capacity = l.states.length) (rcap : profile.2.capacity = r.states.length)
    (mono : ∀ i, svc.now 0 ≤ svc.now i)
    (fanout : Nat)
    (fanBound : ∀ (key : Key (.product q l r)) (labels : List CheckedSet),
      Valid (.product q l r) key → RustSearchExpand.outgoing (.product q l r) key = some labels →
        (RustSearchExpand.representatives labels).length ≤ fanout)
    (fuel : Nat) (st : State (.product q l r)) (s : Store) (report : Report (.product q l r))
    (h : ProductCommon q l r st (RelationAlphabet.checkedServices img address svc) cap deadline a cfgRest s)
    (ready : Ready profile cap st)
    (bound : st.generated + fuel*fanout < 2^64)
    (model : SourceRelation.Search.drive profile cap deadline (productObservation svc) fuel st = some report) :
    Between (proofWorld img (.product q l r) (RelationAlphabet.checkedServices img address svc)) productCode 11
      (productDriverPC report.reason) s
      (ProductDriverExit q l r (RelationAlphabet.checkedServices img address svc) profile cap deadline a cfgRest report) := by
  let checked := RelationAlphabet.checkedServices img address svc
  have monoChecked : ∀ i, checked.now 0 ≤ checked.now i := mono
  induction fuel generalizing st s report with
  | zero =>
    cases queued : st.store.queue with
    | nil =>
      simp [SourceRelation.Search.drive,queuePop,queued] at model
      subst report
      exact (product_empty_head (img:=img) h queued).post (fun _ common => ⟨common,trivial⟩)
    | cons id rest =>
      simp [SourceRelation.Search.drive,queuePop,queued] at model
  | succ gas ih =>
    cases queued : st.store.queue with
    | nil =>
      simp [SourceRelation.Search.drive,queuePop,queued] at model
      subst report
      exact (product_empty_head (img:=img) h queued).post (fun _ common => ⟨common,trivial⟩)
    | cons id rest =>
      have polled := product_popped_head (img:=img) h queued (mono _)
      let active := productObservedHead st rest
      have activeReady := product_pop_ready ready queued
      rw [SourceRelation.Search.drive] at model
      simp only [queuePop,queued] at model
      by_cases expired : deadline ≤ productObservation svc st.observations
      · have expired' : deadline ≤ productObservation checked st.observations := expired
        rw [if_pos expired] at model
        rw [if_pos expired'] at polled
        simp at model
        subst report
        exact polled.post (fun _ h => ⟨h.1,trivial⟩)
      · have expired' : ¬ deadline ≤ productObservation checked st.observations := expired
        rw [if_neg expired] at model
        rw [if_neg expired'] at polled
        have room : st.generated + gas*fanout + fanout < 2^64 := by
          rw [Nat.succ_mul] at bound
          omega
        have activeEq : RustSearchExpand.poll {st with store := {st.store with queue := rest}} = active := rfl
        rw [activeEq] at model
        cases fetched : nodeAt active.store id with
        | none =>
          simp [fetched] at model
        | some node =>
          have valid := product_ready_key activeReady fetched
          have lc : RustNfaSubset.Canonical l.states.length node.key.1 := valid.1
          have rc : RustNfaSubset.Canonical r.states.length node.key.2 := valid.2
          rw [fetched] at model
          cases decision : RustSearchMachine.queryBad (.product q l r) node.key with
          | none => simp [decision] at model
          | some hit =>
            cases hit with
            | true =>
              cases witness : SourceRelation.Search.sourceReconstruct active.store id with
              | none => simp [decision,witness] at model
              | some word =>
                simp [decision,witness] at model
                subst report
                apply polled.then
                intro t ft
                have accepts := product_accept_between (img:=img) ft.1 ft.2 checks classGate node fetched lc rc true decision
                refine accepts.post ?_
                intro u fu
                obtain ⟨common,popped,al,ar,hl,hr,tag,has⟩ := fu
                cases lab : RelationClassifier.label q al ar with
                | none => simp [lab] at has
                | some label =>
                  refine ⟨common,id,node,al,ar,label,fetched,witness,hl,hr,lab,popped,?_,activeReady⟩
                  simpa [lab,RelationClassifier.optValue] using tag
            | false =>
              obtain ⟨ll,rr,outL,outR,outgoing⟩ := product_outgoing_source node.key valid
              let letters := RustSearchExpand.representatives (ll++rr)
              have letterBound : letters.length ≤ fanout := fanBound node.key (ll++rr) valid outgoing
              have stepBound : active.generated + letters.length < 2^64 := by
                change st.generated + letters.length < 2^64
                omega
              simp only [decision, Option.bind_some, Bind.bind, Bool.false_eq_true, ↓reduceIte] at model
              change (SourceRelation.Search.expandAt profile cap id deadline (productObservation svc) active >>= _) = some report at model
              have expandAt : SourceRelation.Search.expandAt profile cap id deadline (productObservation svc) active =
                  SourceRelation.Search.expand profile cap id deadline (productObservation svc) letters active := by
                simp [SourceRelation.Search.expandAt,fetched,outgoing,letters]
              rw [expandAt] at model
              cases expansion : SourceRelation.Search.expand profile cap id deadline (productObservation svc) letters active with
              | none => simp [expansion] at model
              | some result =>
                have account := product_source_expand_account activeReady fetched stepBound expansion
                let through := fun t (ht : ProductCommon q l r active checked cap deadline a cfgRest t ∧ t 26 = .nat id) =>
                  (product_accept_between (img:=img) ht.1 ht.2 checks classGate node fetched lc rc false decision).then
                    (fun u hu =>
                      (product_outgoing_between (svc:=svc) hu.1 hu.2.1 node fetched outer inner leaf alphaGate ok lv rv ll rr outL outR).then
                        (fun v hv => productExpand_exact (svc:=checked) checks lv rv keyGate cloneGate profile lcap rcap monoChecked node lc rc letters active v result hv
                          fetched stepBound expansion))
                cases result with
                | complete after =>
                  simp [expansion] at model
                  have nextReady : Ready profile cap after := account.1
                  have newBound : after.generated + gas*fanout < 2^64 := by
                    rw [account.2.2.1]
                    change st.generated + letters.length + gas*fanout < 2^64
                    omega
                  apply polled.then
                  intro t ht
                  apply (through t ht).then
                  intro u hu
                  exact ih after u report hu nextReady newBound model
                | timeout after suffix =>
                  simp [expansion] at model
                  subst report
                  apply polled.then
                  intro t ht
                  exact (through t ht).post (fun _ h => ⟨h,trivial⟩)
                | limit after suffix =>
                  simp [expansion] at model
                  subst report
                  apply polled.then
                  intro t ht
                  exact (through t ht).post (fun _ h => ⟨h,trivial⟩)

end RegexRel.OneReader.RelationSearch
