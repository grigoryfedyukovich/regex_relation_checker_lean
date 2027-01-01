import RegexRel.OneReader.RelationSingleOutgoingCommon
import RegexRel.OneReader.RelationSingleExpandExact

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key Valid Profile)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt queuePop)
open RustSearchExpand (Ready Account)
open RustSearchDriver (Report Stop)
open RustAstAdapter (CheckedSet)
open RelationSearchCapture (singleCode)
open RelationAlphabet (checkedServices AddressOK representativeGate)
open TimedWorker (NfaChecks graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem singleReady_pop {g} (profile : Profile (.single g)) (cap : Nat)
    (before : State (.single g)) (head : Nat) (tail : List Nat)
    (safe : Ready profile cap before) (shape : before.store.queue = head :: tail) :
    Ready profile cap (observedHead before tail) := by
  have shrank : tail.length ≤ before.store.queue.length := by rw [shape]; simp
  let former := safe.store
  refine ⟨⟨former.nodesFit, former.keysFit, shrank.trans former.queueFits, former.uniqueNodes,
    former.uniqueKeys, former.admitted, ?_, former.synchronized, former.pendingNew⟩,
    ⟨safe.parents.root, safe.parents.child⟩, ⟨safe.edges.initialized, safe.edges.connected⟩,
    safe.counts, shrank.trans safe.queue⟩
  intro id used
  exact former.queued id (shape ▸ List.mem_cons_of_mem head used)

def singleStopPC : Stop → Nat
  | .exhausted => 65
  | .found _ => 21
  | .timeoutHead _ => 15
  | .timeoutExpansion _ _ => 46
  | .stateLimit _ _ => 58

def SingleTerminal (g : Nfa) (svc : Services) (cap deadline : Nat)
    (a : Val) (cfgRest : List Val) (report : Report (.single g)) (s : Store) : Prop :=
  SingleCommon g report.after svc cap deadline a cfgRest s ∧
  match report.reason with
  | .found word =>
    ∃ id, s 23 = .nat id ∧ id < report.after.store.nodes.length ∧
      SourceRelation.Search.sourceReconstruct report.after.store id = some word
  | _ => True

theorem singleReady_live {g profile cap st} (safe : Ready (query:=.single g) profile cap st) :
    SourceRelation.Search.Live cap st :=
  ⟨safe.store.nodesFit,safe.counts,safe.queue⟩

/-- Arbitrarily many iterations of the actual pinned head/acceptance/expansion
loop, with a finite source-model fuel and a conservative machine-word budget.
No assumed chosen head, branch, successor, or expansion result. -/
theorem singleDrive_exact {img g svc address cap deadline a cfgRest}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (outerGate : RelationOutgoing.outer.check img = true)
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (repGate : representativeGate img = true) (ok : AddressOK address)
    (profile : RustSearchMachine.Side g) (capacity : profile.capacity = g.states.length)
    (monotone : ∀ i, svc.now 0 ≤ svc.now i)
    (fanout wordLimit : Nat) (wordFits : wordLimit < 2^64)
    (width : ∀ (key : Key (.single g)) labels, Valid (.single g) key →
      RustSearchExpand.outgoing (.single g) key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (fuel : Nat) (st : State (.single g)) (s : Store) (report : Report (.single g))
    (h : SingleCommon g st (checkedServices img address svc) cap deadline a cfgRest s)
    (ready : Ready profile cap st) (bound : st.generated + fuel * fanout ≤ wordLimit)
    (model : SourceRelation.Search.drive profile cap deadline (singleObservation svc) fuel st = some report) :
    Between (proofWorld img (.single g) (checkedServices img address svc)) singleCode 10 (singleStopPC report.reason) s
      (SingleTerminal g (checkedServices img address svc) cap deadline a cfgRest report) := by
  induction fuel generalizing st s report with
  | zero =>
    cases shape : st.store.queue with
    | nil =>
      simp [SourceRelation.Search.drive,queuePop,shape] at model
      subst report
      exact (emptyHead_common (img:=img) h shape).post (fun _ p => ⟨p,trivial⟩)
    | cons id ids => simp [SourceRelation.Search.drive,queuePop,shape] at model
  | succ fuel ih =>
    cases shape : st.store.queue with
    | nil =>
      simp [SourceRelation.Search.drive,queuePop,shape] at model
      subst report
      exact (emptyHead_common (img:=img) h shape).post (fun _ p => ⟨p,trivial⟩)
    | cons id ids =>
      let active := observedHead st ids
      have activeEq : RustSearchExpand.poll {st with store := {st.store with queue := ids}} = active := rfl
      have safe := singleReady_pop profile cap st id ids ready shape
      have inside : id < st.store.nodes.length := ready.store.queued id (by rw [shape]; simp)
      have inside' : id < active.store.nodes.length := inside
      obtain ⟨log,history⟩ := h.clockLog
      have headPath := poppedHead_common (img:=img) h history shape (monotone _)
      rw [SourceRelation.Search.drive,queuePop,shape] at model
      change (if deadline ≤ singleObservation svc st.observations then some _ else _) = some report at model
      rw [activeEq] at model
      by_cases late : deadline ≤ singleObservation svc st.observations
      · have late' : deadline ≤ headObservation (checkedServices img address svc) st := late
        rw [if_pos late] at model
        cases model
        rw [if_pos late'] at headPath
        exact headPath.post (fun _ p => ⟨p.1,trivial⟩)
      · have late' : ¬ deadline ≤ headObservation (checkedServices img address svc) st := late
        rw [if_neg late] at model
        rw [if_neg late'] at headPath
        let n := active.store.nodes[id]
        have found : nodeAt active.store id = some n := List.getElem?_eq_getElem inside'
        have canonical : Valid (.single g) n.key :=
          safe.store.admitted n.key ((safe.store.synchronized n.key).mpr
            (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? found))))
        rw [found] at model
        cases bad : RustSearchMachine.queryBad (.single g) n.key with
        | none => simp [bad] at model
        | some matched =>
          have accepted : RustNfaSubset.accepting g n.key = some matched := bad
          simp only [Bind.bind,Option.bind,bad] at model
          have head := headPath.then (fun t p => headAccept_common (img:=img) p.1 p.2 n found canonical checks matched accepted)
          cases matched with
          | true =>
            cases wordEq : SourceRelation.Search.sourceReconstruct active.store id with
            | none => simp [wordEq] at model
            | some word =>
              simp [wordEq] at model
              subst report
              exact head.post (fun t p => ⟨p.1, id, p.2, inside',wordEq⟩)
          | false =>
            have room : ∀ labels, RustSearchExpand.outgoing (.single g) n.key = some labels →
                active.generated + (2 + 2 * RustNfaOutgoing.intervals labels) ≤ wordLimit := by
              intro labels out
              have budget := width n.key labels canonical out
              change st.generated + _ ≤ wordLimit
              rw [Nat.succ_mul] at bound
              omega
            obtain ⟨labels,result,listEq,executed,account⟩ :=
              RustSearchExpand.expand_contract profile cap id deadline wordLimit (singleObservation svc) active n safe found room
            have src := (SourceRelation.Search.expandAt_agrees profile cap id deadline (singleObservation svc) active (singleReady_live safe)).1
            rw [executed] at src
            have expanded : SourceRelation.Search.expand profile cap id deadline (singleObservation svc)
                (RustSearchExpand.representatives labels) active = some result := by
              simpa [SourceRelation.Search.expandAt,found,listEq] using src
            have lenBound := RustSearchExpand.length_bound labels
            have bnd : active.generated + (RustSearchExpand.representatives labels).length < 2^64 :=
              (Nat.add_le_add_left lenBound _).trans_lt ((room labels listEq).trans_lt wordFits)
            have out : RustNfaOutgoing.outgoing g n.key = some labels := listEq
            have outgoing := head.then (fun t p => outgoing_common (img:=img) (svc:=svc) outerGate innerGate leaf repGate ok (graphReserve g) valid p.1 p.2 n found labels out)
            have full := outgoing.then (fun t p => singleExpand_exact (img:=img) (svc:=checkedServices img address svc) checks valid gate cg profile capacity monotone n canonical
              (RustSearchExpand.representatives labels) active t result p found bnd expanded)
            rw [src] at model
            cases result with
            | complete after =>
              change SourceRelation.Search.drive profile cap deadline (singleObservation svc) fuel after = some report at model
              have afterBound : after.generated + fuel * fanout ≤ wordLimit := by
                obtain ⟨_,_,gen,_⟩ := account
                rw [gen]
                have w := (RustSearchExpand.length_bound labels).trans (width n.key labels canonical listEq)
                change st.generated + (RustSearchExpand.representatives labels).length + fuel * fanout ≤ wordLimit
                rw [Nat.succ_mul] at bound
                omega
              exact full.then (fun t p => ih after t report p account.1 afterBound model)
            | timeout after suffix =>
              simp at model
              subst report
              exact full.post (fun t p => ⟨p,trivial⟩)
            | limit after suffix =>
              simp at model
              subst report
              exact full.post (fun t p => ⟨p,trivial⟩)

end RegexRel.OneReader.RelationSearch
