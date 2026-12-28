module

public import RegexRel.SourceMatch.Trust.NativeJointDot14
public import RegexRel.SourceMatch.Trust.NativePaidRepeat14
public import RegexRel.SourceMatch.Trust.NativeVecPayStore14

/-! Lift the paid dot allocator's heap frame through expression delivery
and the repetition pop. The parts reservation can sit anywhere below the
old frontier, alongside the older native set owners. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayDotPrefix14

open NativePaidRepeat14 (Image funded)
open NativeParserStore14 (Physical Arena dot_ready)
open NativeParserFrame14 (classRoom VacantAbove atomFrame)
open NativeParserStack14 (atomIn)
open NativeParserWire14 (Next Success)
open NativeClassScan14 (InputCell)
open NativeRepeatDot14 (Payload carry span)
open NativePaidDotRoute14 (price beforeGrowth bumpedCall)
open NativeAtomDot14 (frontier)
open NativeNormalize14 (registered footprint)
open NativeVecPayStore14 (Carries)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

def nextFunds (cursor : Cursor Policy) (funds : Nat) : Nat :=
  funds-price cursor.config.alphabet cursor.config.dotMatchesNewline

def postArena (a : Arena) (p : Policy) (ret : NativeDomainOwners14.Returned) : Arena :=
  (carry a p ret 0).arena

theorem draw_result {im : NativeAtomDot14.Image raw manifest} {r : Ref} {cell : InputCell}
    {caller : NativeAtomDot14.Caller} {call : NativeDotDispatch14.Call} {funds left : Nat}
    {ret : NativeDomainOwners14.Returned} {stack : NativeFrame14.Stack NativeDotExpr14.Value}
    {block : Nat} (routed : NativeDotDispatch14.enter im r cell = some call)
    (ran : NativeDotDispatch14.run im r cell caller funds = some (.done call.cell left ret stack block)) :
    NativeAtomDot14.draw caller call.mode call.skip funds = some (.returned left ret) := by
  unfold NativeDotDispatch14.run at ran
  rw [routed] at ran
  simp only [Option.bind_some,Bind.bind] at ran
  obtain ⟨result,drawn,done⟩ := Option.bind_eq_some_iff.mp ran
  cases result with
  | denied => cases done
  | returned remaining raw =>
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp done
    cases same
    exact drawn

private theorem fold_empty_plan {operands start xs out}
    (ran : NativeGrow14.fold operands start xs = some out) (empty : start.plan = []) :
    out.slot = start.slot := by
  induction xs generalizing start with
  | nil =>
    change some start = some out at ran
    cases ran
    rfl
  | cons x xs ih =>
    obtain ⟨mid,pushed,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨items,loaded⟩ := NativeGrow14.push_loaded pushed
    cases NativeGrow14.push_cases loaded pushed with
    | spare =>
      have same := ih rest empty
      exact same
    | grow _ _ _ _ response =>
      rw [empty] at response
      contradiction

private theorem first_grows {p : NativeDotGrowth14.Prepared} {x mid}
    (pushed : NativeGrow14.push p.operands p.growth x = some mid)
    (empty : p.growth.slot.region.capacity = 0) :
    mid.slot.region.epoch = p.growth.slot.region.epoch + 1 := by
  obtain ⟨items,loaded⟩ := NativeGrow14.push_loaded pushed
  cases NativeGrow14.push_cases loaded pushed with
  | spare _ room => omega
  | grow => rfl

private theorem initial_epoch {before kept mode index p}
    (plan : NativeDotPlan14.Admitted before kept mode index p) :
    p.growth.slot.region.epoch = 0 := by
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec plan.allocated
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨_,_⟩,alloc,rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  have reg := NativeHeapGuard14.allocate_registered alloc
  have sameRegion := Option.some.inj (plan.ready.outputRegion.symm.trans reg)
  rw [sameRegion]
  rfl

private theorem returned_epoch {c : NativeAtomDot14.Caller} {mode : Alphabet} {skip : Bool}
    {funds left : Nat} {ret : NativeDomainOwners14.Returned}
    (valid : NativeAtomDot14.ValidCaller c) (space : frontier c.limit mode skip < 2^63)
    (ran : NativeAtomDot14.draw c mode skip funds = some (.returned left ret)) :
    ret.result.epoch ≤ 1 := by
  cases skip with
  | true =>
    have bound : NativeDotDomain14.mark mode (NativeSuffix14.nextIndex c.limit) ≤ 2^64 := by
      change NativeDotDomain14.mark mode (NativeSuffix14.nextIndex c.limit) < 2^63 at space
      omega
    let unused := NativeDotOperands14.storage 0
    obtain ⟨out,complete,done⟩ :=
      NativeDotSkip14.succeeds (s := c.u) (mode := mode) unused unused valid.heap valid.fence
        (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) bound
    have value : ret = out := by
      simp [NativeAtomDot14.draw,← show unused = NativeDotOperands14.storage 0 from rfl,complete] at ran
      exact ran.2.symm
    rw [value, done.domain.place]
    exact (show 0 ≤ 1 by decide)
  | false =>
    obtain ⟨p,before,pre⟩ := NativeDotCaller14.construct valid.heap valid.fence space
    change NativeDotCaller14.run c.u c.kept c.limit mode funds = _ at ran
    unfold NativeDotCaller14.run at ran
    rw [pre.entered] at ran
    simp only [Option.bind_some,Bind.bind] at ran
    cases halted : (p.pay funds).stop with
    | some reason =>
      cases reason <;> simp [halted] at ran
    | none =>
      simp only [halted] at ran
      obtain ⟨out,finished,same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      have folded := NativePaidGrowth14.fold_success halted
      obtain ⟨first,rest,mid,next,emitted,pushed,_,noPlan,tail⟩ := NativeDotPrice14.first pre.plan
      rw [emitted] at folded
      have apart : NativeGrow14.fold p.operands p.growth (first :: rest) = some next :=
        Option.bind_eq_some_iff.mpr ⟨mid,pushed,tail⟩
      have equal := Option.some.inj (folded.symm.trans apart)
      have frame := fold_empty_plan tail noPlan
      have effect := NativeDotReturn14.succeeds pre.plan.ready pre.sources halted
      obtain ⟨actual,got,proved⟩ := effect
      cases Option.some.inj (got.symm.trans finished)
      rw [proved.result]
      change (p.pay funds).state.slot.region.epoch ≤ 1
      have payState : (p.pay funds).state = next := by
        unfold NativeDotGrowth14.Prepared.pay
        rw [emitted]
        exact equal
      rw [payState,frame,first_grows pushed pre.plan.capacity,initial_epoch pre.plan]

theorem funded_carries (im : Image raw manifest)
    {b cap funds : Nat} {a : Arena} {s : Physical} {r : Ref}
    {cell : InputCell} {cursor : Cursor Policy}
    (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (enough : price cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds)
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63)
    (identityBound : a.u.owners.nextId + 4 ≤ 2^64) :
    ∃ ret next requests, NativePaidRepeat14.run im b cap a s r cell funds =
      some (updated cell cursor,⟨requests,nextFunds cursor funds,.ok next⟩) ∧
      Success b cap s r (span cursor ret) (updated cell cursor) {cursor with pos := cursor.pos+1}
        (carry a cursor.config ret (nextFunds cursor funds)) (some next) ∧
      next.state.2.arena = postArena a cursor.config ret ∧
      Carries a next.state.2.arena ∧ ret.result ∉ a.kept ∧
      NativeVecPayBytes14.Fits (span cursor ret) ∧
      (⟨requests,nextFunds cursor funds,.ok next⟩ :
        NativePlacementPayMeter14.Receipt NativePlacementPay14.Checkpoint (Next Payload)).conserves funds := by
  let c := NativeParserStore14.dot a b cap (atomIn b s r)
  have caller := dot_ready (a := a) s r room valid
  obtain ⟨parent,ret,stack,requests,ran,previous,census,placed⟩ :=
    NativePaidDotRoute14.funded_execution (im := NativePaidRepeat14.image im)
      caller valid.exact live exclusive related width found isDot enough space
  have routed := (NativePaidDotRoute14.receiver (im := NativePaidRepeat14.image im)
    live exclusive related width found isDot).1
  have drawn := draw_result routed previous
  obtain ⟨raw,physical,storageRan,oldDraw,paid⟩ :=
    NativePaidDotRoute14.funded_storage (im := NativePaidRepeat14.image im) caller
      cursor.config.alphabet cursor.config.dotMatchesNewline funds enough space
  have eq : raw = ret := by
    change NativeAtomDot14.draw c cursor.config.alphabet cursor.config.dotMatchesNewline _ = _ at drawn
    cases Option.some.inj (oldDraw.symm.trans drawn)
    rfl
  subst raw
  change NativePlacementPay14.run a.u a.kept a.limit cursor.config.alphabet
    cursor.config.dotMatchesNewline funds = _ at storageRan
  have bill : requests = physical := by
    have fromRoute := ran
    have exactCall : NativePaidDotRoute14.atCall c (bumpedCall cell cursor) funds =
        ⟨requests,nextFunds cursor funds,.ok ⟨ret,stack,71⟩⟩ := by
      simp [NativePaidDotRoute14.run,routed] at fromRoute
      exact fromRoute
    have readPaid := congrArg NativePlacementPayMeter14.Receipt.accepted exactCall
    unfold NativePaidDotRoute14.atCall at readPaid
    have quoted : NativePlacementPay14.run c.u c.kept c.limit (bumpedCall cell cursor).mode
        (bumpedCall cell cursor).skip funds = _ := storageRan
    rw [NativePlacementPayMeter14.bind_accepted quoted] at readPaid
    cases delivered : NativePaidDotRoute14.finish c (bumpedCall cell cursor) ret <;>
      simpa [NativePlacementPayMeter14.lift,NativePlacementPayMeter14.Receipt.prepend,delivered]
        using readPaid.symm
  obtain ⟨keeps, lower⟩ := NativeJointDot14.returned
    (NativePaidDotRoute14.Image.placement (NativePaidRepeat14.image im)).returns
    valid.heap valid.fence space storageRan
  obtain ⟨region,_,reg,_⟩ := census.heap.live ret.result (by simp)
  have above := (lower region reg).1
  have extent := (census.fence.bounds ret.result (by simp) region reg).1
  change ret.result.address + 24 ≤ frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline at extent
  have post : Carries a (postArena a cursor.config ret) := by
    refine ⟨census,above.trans (Nat.le_trans (Nat.le_add_right _ _) extent),keeps,
      fun _ member => List.mem_cons_of_mem _ member,?_⟩
    intro p member region present
    rcases List.mem_cons.mp member with rfl | prior
    · obtain ⟨head, data⟩ := lower region present
      refine Or.inr fun q hit => ?_
      rcases hit with ⟨low,_⟩ | ⟨low,hi⟩
      · exact head.trans low
      · exact (data (by omega)).trans low
    · exact Or.inl ⟨prior,(NativeHeapGuard14.registered_frame (paid.frame p prior)).symm.trans present⟩
  let payload := carry a cursor.config ret (nextFunds cursor funds)
  obtain ⟨t,out,ready,ranNext,same,state,parentLive,expired,outside⟩ :=
    NativeParserWire14.direct im.site room fresh parent exclusive related (span cursor ret) payload
  have finished : NativePaidRepeat14.run im b cap a s r cell funds =
      some (updated cell cursor,⟨requests,nextFunds cursor funds,.ok out⟩) := by
    change stack (atomFrame b).base = _ at placed
    unfold span payload nextFunds at ranNext
    simp [NativePaidRepeat14.run,NativeParserTransfer14.entry_eq room fresh,
      NativeParserSite14.receiver_eq,ran,NativePaidRepeat14.finish,placed,parent,ranNext,nextFunds]
    rfl
  refine ⟨ret,out,requests,finished,⟨t,out,ready,rfl,same,state,parentLive,expired,outside⟩,
    ?_,?_,paid.fresh,?_,?_⟩
  · rw [state]
    rfl
  · rw [state]
    exact post
  · obtain ⟨allocation,located,_⟩ := paid.owned
    obtain ⟨stored,place⟩ := NativeLoan14.locate_sound located
    have ids := NativeRegistry14.id_lt_nextId paid.heap.registry stored
    have sameId := congrArg NativeLoan14.Place.id place
    have count := paid.counter
    change _ = a.u.owners.nextId + _ at count
    have cap : ret.state.owners.nextId ≤ 2^64 := by
      rw [count]
      split <;> omega
    have id : ret.result.id < 2^64 := by
      rw [← sameId]
      exact ids.trans_le cap
    have epoch := returned_epoch caller space drawn
    have lo := (RustParserStream.offset_bounded cursor.input cursor.pos).trans_lt width
    have hi := (RustParserStream.offset_bounded cursor.input (cursor.pos+1)).trans_lt width
    exact ⟨(show ret.result.address < 2^64 by omega),id,(show ret.result.epoch < 2^64 by omega),lo,hi⟩
  · have conserved := NativePlacementPay14.conserves a.u a.kept a.limit
      cursor.config.alphabet cursor.config.dotMatchesNewline funds
    rw [storageRan,← bill] at conserved
    exact conserved

end RegexRel.SourceMatch.Trust.NativeVecPayDotPrefix14
