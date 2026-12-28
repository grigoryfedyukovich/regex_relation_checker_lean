module

public import RegexRel.SourceMatch.Trust.NativeAlphabetGrowthEntry14
public import RegexRel.SourceMatch.Trust.MirPaidClassSubtractAgreement14

/-! Class publication gates each push by simultaneously live storage.
This journal does not spend a cumulative growth bank. The bank schedules
physical allocations, and the live-byte gate decides whether the next
native push may run. A denial retains the heap before that push. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetJournal14

open NativeAlphabetGrowth14 (Prepared Admitted emitted)
open NativeDomain14 (Slot fetch)
open NativeGrow14 (State push)
open MirNormalization14 (WordInterval project)
open MirPaid14 (Meter Exec lift)
open MirPaidClassPublish14 (request reserve)
open MirPaidClassLoopAgreement14 (pushes pushes_range)
open ClassPublicationTimeline (pushSlots)

structure Result where
  state : State
  accepted : Nat
  journal : Exec State

def fold (meter : Meter) (cursor raw domain : Nat) (operands : List Slot) :
    State → List WordInterval → Result
  | s, [] => ⟨s,0,MirPaid14.pure s⟩
  | s, x :: xs =>
    match fetch s.bytes s.slot with
    | none => ⟨s,0,lift none⟩
    | some current =>
      let step := reserve meter cursor (.push current.length)
        (raw+domain+pushSlots current.length) fun _ => lift (push operands s x)
      match step.output with
      | .error stop => ⟨s,0,⟨step.admitted,.error stop⟩⟩
      | .ok none => ⟨s,0,⟨step.admitted,.ok none⟩⟩
      | .ok (some next) =>
        let tail := fold meter cursor raw domain operands next xs
        ⟨tail.state,tail.accepted+1,tail.journal.prepend step.admitted⟩

def rawCapacity (clip : Bool) (p : Prepared) : Nat :=
  if clip then p.a.region.capacity else p.b.region.capacity

def domainCapacity (clip : Bool) (p : Prepared) : Nat :=
  if clip then p.b.region.capacity else p.a.region.capacity

def run (meter : Meter) (cursor : Nat) (clip : Bool) (p : Prepared) : Result :=
  fold meter cursor (rawCapacity clip p) (domainCapacity clip p) [p.a,p.b] p.growth
    (emitted clip p.xs p.ys)

structure Trace (meter : Meter) (cursor raw domain : Nat) (operands : List Slot)
    (initial : State) (previous words : List WordInterval) (complete : State) (out : Result) : Prop where
  journal : out.journal = Journal.walk meter.fails meter.parents
    (pushes cursor raw domain previous.length words.length) (fun _ => MirPaid14.pure complete)
  acceptedFold : NativeGrow14.fold operands initial (words.take out.accepted) = some out.state
  read : fetch out.state.bytes out.state.slot = some (previous ++ words.take out.accepted)
  count : out.accepted = out.journal.admitted.length
  ending : match out.journal.output with
    | .ok value => value = some out.state ∧ out.state = complete ∧ out.accepted = words.length
    | .error halt => out.accepted < words.length ∧
        meter.bytes < 8*(raw+domain+pushSlots (previous.length + out.accepted)) ∧
        halt = ⟨request cursor (.push (previous.length + out.accepted))
          (raw+domain+pushSlots (previous.length + out.accepted)),.publish cursor :: meter.parents⟩

theorem fold_exact {operands initial previous words complete}
    (meter : Meter) (cursor raw domain : Nat)
    (loaded : fetch initial.bytes initial.slot = some previous)
    (native : NativeGrow14.fold operands initial words = some complete) :
    Trace meter cursor raw domain operands initial previous words complete
      (fold meter cursor raw domain operands initial words) := by
  induction words generalizing initial previous with
  | nil =>
    cases native
    exact ⟨rfl,rfl,by simpa [fold] using loaded,rfl,⟨rfl,rfl,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp native
    let slots := raw+domain+pushSlots previous.length
    let cut := request cursor (.push previous.length) slots
    by_cases short : meter.bytes < 8*slots
    · have stopped := MirPaidClassPublish14.reserve_stop meter cursor (.push previous.length)
        slots (fun _ => lift (push operands initial x)) short
      have foldStop : fold meter cursor raw domain operands initial (x::xs) =
          ⟨initial,0,⟨[],.error ⟨cut,.publish cursor :: meter.parents⟩⟩⟩ := by
        simp only [fold,loaded]
        change (match (reserve meter cursor (.push previous.length) slots
            (fun _ => lift (push operands initial x))).output with
          | .error h => _
          | .ok none => _
          | .ok (some next) => _) = _
        rw [stopped]
      have fails : meter.fails cut = true := by
        simp [MirPaid14.Meter.fails,ParserClassTimeline.denied,cut,request,
          ClassPublicationTimeline.Cut.bytes,short]
      rw [foldStop]
      refine ⟨?_,rfl,by simpa using loaded,rfl,?_⟩
      · change _ = Journal.issue meter.fails meter.parents cut _
        rw [Journal.issue,ite_eq_left fails]
        rfl
      · simp [cut,slots,short]
    · have enough := Nat.le_of_not_gt short
      have paid := MirPaidClassPublish14.reserve_paid meter cursor (.push previous.length)
        slots (fun _ => lift (push operands initial x)) enough
      have foldStep : fold meter cursor raw domain operands initial (x::xs) =
          let rest := fold meter cursor raw domain operands mid xs
          ⟨rest.state,rest.accepted+1,rest.journal.prepend [cut]⟩ := by
        simp only [fold,loaded]
        change (match (reserve meter cursor (.push previous.length) slots
            (fun _ => lift (push operands initial x))).output with
          | .error h => _
          | .ok none => _
          | .ok (some next) => _) = _
        rw [paid,step]
        rfl
      have fails : meter.fails cut = false := by
        simp [MirPaid14.Meter.fails,ParserClassTimeline.denied,cut,request,
          ClassPublicationTimeline.Cut.bytes,short]
      have after : fetch mid.bytes mid.slot = some (previous ++ [x]) :=
        NativeGrow14.push_exact loaded step
      obtain ⟨journal,acceptedFold,read,count,ending⟩ := ih after tail
      rw [foldStep]
      have countNext : (previous ++ [x]).length = previous.length+1 := by simp
      refine ⟨?_,?_,?_,?_,?_⟩
      · dsimp only
        rw [journal,countNext]
        change _ = Journal.issue meter.fails meter.parents cut _
        simp [Journal.issue,fails]
      · simpa [NativeGrow14.fold,step,List.take_succ_cons] using acceptedFold
      · simpa [List.take_succ_cons,List.append_assoc] using read
      · simp [Journal.Receipt.prepend,count,Nat.add_comm]
      · simp only [Journal.Receipt.prepend]
        cases h : (fold meter cursor raw domain operands mid xs).journal.output with
        | ok v =>
          rw [h] at ending
          exact ⟨ending.1,ending.2.1,by rw [ending.2.2,List.length_cons]⟩
        | error halt =>
          rw [h,countNext] at ending
          obtain ⟨lt,short,eq⟩ := ending
          exact ⟨by simp only [List.length_cons]; omega,
            by simpa [Nat.add_assoc,Nat.add_comm 1] using short,
            by simpa [Nat.add_assoc,Nat.add_comm 1] using eq⟩

theorem exact {before kept index clip p bankUpper}
    (meter : Meter) (cursor : Nat) (admitted : Admitted before kept index clip p bankUpper) :
    ∃ full, NativeGrow14.fold [p.a,p.b] p.growth (emitted clip p.xs p.ys) = some full ∧
      Trace meter cursor (rawCapacity clip p) (domainCapacity clip p) [p.a,p.b] p.growth []
        (emitted clip p.xs p.ys) full (run meter cursor clip p) := by
  obtain ⟨full,native⟩ := NativeGrow14.fold_attempt admitted.ready.empty admitted.planned
  exact ⟨full,native,fold_exact meter cursor _ _ admitted.ready.empty native⟩

theorem same_paid {before kept index clip p bankUpper}
    (meter : Meter) (cursor funds : Nat) (admitted : Admitted before kept index clip p bankUpper)
    (capacityPaid : (p.pay clip funds).stop = none)
    (livePaid : ∃ value, (run meter cursor clip p).journal.output = .ok value) :
    (run meter cursor clip p).state = (p.pay clip funds).state := by
  obtain ⟨full,native,trace⟩ := exact meter cursor admitted
  obtain ⟨value,ok⟩ := livePaid
  have ended := trace.ending
  rw [ok] at ended
  have paid := NativePaidGrowth14.fold_success capacityPaid
  exact ended.2.1.trans (Option.some.inj (native.symm.trans paid))

theorem accepted_state {before kept index clip p bankUpper}
    (meter : Meter) (cursor : Nat) (admitted : Admitted before kept index clip p bankUpper) :
    let out := run meter cursor clip p
    fetch out.state.bytes out.state.slot = some ((emitted clip p.xs p.ys).take out.accepted) ∧
    fetch out.state.bytes p.a = some p.xs ∧ fetch out.state.bytes p.b = some p.ys ∧
    ∀ q, q < NativeSuffix14.header index → out.state.bytes q = before.bytes q := by
  obtain ⟨_,_,receipt⟩ := exact meter cursor admitted
  have fold := receipt.acceptedFold
  refine ⟨receipt.read,NativeGrow14.fold_preserved fold (by simp) admitted.ready.leftRead,
    NativeGrow14.fold_preserved fold (by simp) admitted.ready.rightRead,?_⟩
  intro q below
  refine (NativeGrow14.fold_frame fold q ?_ ?_ ?_).trans (admitted.ready.below q below)
  · exact Or.inl (admitted.ready.location.symm ▸ below)
  · rw [NativeGrow14.Outside,admitted.ready.cap]
    omega
  · intro a mem
    rw [admitted.bank] at mem
    have floor := NativeGrowSuffix14.plan_floor mem
    unfold NativeSuffix14.data at floor
    exact Or.inl (by omega)

theorem denied {before kept index clip p bankUpper stop}
    (meter : Meter) (cursor : Nat) (admitted : Admitted before kept index clip p bankUpper)
    (stopped : (run meter cursor clip p).journal.output = .error stop) :
    let out := run meter cursor clip p
    ∃ word, (emitted clip p.xs p.ys)[out.accepted]? = some word ∧
      fetch out.state.bytes out.state.slot = some ((emitted clip p.xs p.ys).take out.accepted) ∧
      meter.bytes < 8*(rawCapacity clip p+domainCapacity clip p+pushSlots out.accepted) ∧
      stop = ⟨request cursor (.push out.accepted)
        (rawCapacity clip p+domainCapacity clip p+pushSlots out.accepted),.publish cursor :: meter.parents⟩ := by
  obtain ⟨_,_,receipt⟩ := exact meter cursor admitted
  have ending := receipt.ending
  rw [stopped] at ending
  obtain ⟨lt,short,cause⟩ := ending
  exact ⟨_,List.getElem?_eq_getElem lt,receipt.read,by simpa using short,by simpa using cause⟩

/-- Compare the byte-backed push result with the typed cell's emitted
order. Erasure retains the exact first rejected allocation request. -/
def observation (decode : α → Option (List Interval))
    (r : ClassLiveReceipt.Receipt (Option α)) :
    List ParserClassTimeline.Cut × Except ParserClassTimeline.Cut (Option (List Interval)) :=
  (r.admitted,r.output.map (fun a => a.bind decode))

private theorem observe_follow (fails : ParserClassTimeline.Cut → Bool)
    (cuts : List ParserClassTimeline.Cut) (f : α → Option (List Interval))
    (g : β → Option (List Interval)) {a : Option α} {b : Option β}
    (same : a.bind f = b.bind g) :
    observation f (ClassLiveReceipt.follow fails cuts (ClassLiveReceipt.Receipt.pure a)) =
      observation g (ClassLiveReceipt.follow fails cuts (ClassLiveReceipt.Receipt.pure b)) := by
  induction cuts with
  | nil => simp [ClassLiveReceipt.follow,observation,ClassLiveReceipt.Receipt.pure,Except.map,same]
  | cons c cs ih =>
    unfold ClassLiveReceipt.follow ClassLiveReceipt.issue
    by_cases h : fails c = true
    · simp [h,observation,ClassLiveReceipt.Receipt.stop,Except.map]
    · simp only [h,Bool.false_eq_true,ite_false]
      have transform (r : ClassLiveReceipt.Receipt (Option α)) :
          observation f (r.prepend [c]) = (c :: (observation f r).1,(observation f r).2) := rfl
      have transform' (r : ClassLiveReceipt.Receipt (Option β)) :
          observation g (r.prepend [c]) = (c :: (observation g r).1,(observation g r).2) := rfl
      rw [transform,transform',ih]

def nativeValues (state : State) : Option (List Interval) :=
  NativeDomain14.values state.bytes state.slot

def typedValues (out : MirNormalization14.Vector) : Option (List Interval) :=
  out.contents.map (fun xs => xs.reverse.map project)

def typed (meter : Meter) (cursor raw domain : Nat) (clip : Bool) (p : Prepared) :
    Exec MirNormalization14.Vector :=
  let out := MirBorrow14.fresh p.result.id ([] : List WordInterval)
  if clip then
    MirPaidClassPublish14.intersection meter cursor raw domain p.xs p.ys
      (p.xs.length+p.ys.length+1) 0 0 out
  else
    MirPaidClassPublish14.subtraction meter cursor raw domain p.ys (p.xs.length+1)
      (MirBorrow14.fresh (p.result.id+1) p.xs) out

private theorem typed_exact (meter : Meter) (cursor raw domain : Nat)
    {clip : Bool} {p : Prepared}
    (left : p.xs.length < 2^64) (right : p.ys.length < 2^64) :
    ∃ out, typedValues out = some ((emitted clip p.xs p.ys).map project) ∧
      MirPaidAgreement14.Agrees meter (typed meter cursor raw domain clip p)
        ⟨pushes cursor raw domain 0 (emitted clip p.xs p.ys).length,some out⟩ := by
  cases clip
  · obtain ⟨out, ran⟩ := MirPaidClassSubtractAgreement14.subtraction_exact meter cursor raw domain
      p.ys p.xs [] (MirBorrow14.fresh (p.result.id+1) p.xs)
      (MirBorrow14.fresh p.result.id []) rfl rfl rfl rfl
    refine ⟨out.cell,?_,?_⟩
    · rw [typedValues,out.contents]
      apply congrArg some
      simpa [emitted,NativeSubtract14.subtractWords_project] using out.exactValue
    · simpa only [typed,Bool.false_eq_true,ite_false,emitted,
        NativeSubtract14.subtractWords_length,NativeSubtract14.expected,List.length_nil] using ran
  · obtain ⟨out, ran⟩ := MirPaidClassLoopAgreement14.intersection_initial meter cursor raw domain
      p.result.id p.xs p.ys left right
    refine ⟨out.cell,?_,?_⟩
    · rw [typedValues,out.contents]
      apply congrArg some
      simpa [emitted,NativeIntersect14.intersectWords_project] using out.exactValue
    · have len := congrArg List.length (NativeIntersect14.intersectWords_project p.xs p.ys)
      rw [List.length_map] at len
      simpa only [typed,ite_true,emitted,len,pushes_range,List.range_eq_range'] using ran

theorem typed_agrees {before kept index clip p bankUpper}
    (meter : Meter) (cursor : Nat) (admitted : Admitted before kept index clip p bankUpper) :
    observation nativeValues (run meter cursor clip p).journal.erase =
      observation typedValues
        (typed meter cursor (rawCapacity clip p) (domainCapacity clip p) clip p).erase := by
  obtain ⟨full,native,trace⟩ := exact meter cursor admitted
  have left := NativeSet14.width admitted.ready.leftRead
  have right := NativeSet14.width admitted.ready.rightRead
  have fullRead := NativeGrow14.fold_exact admitted.ready.empty native
  obtain ⟨cell,value,agrees⟩ := typed_exact meter cursor (rawCapacity clip p) (domainCapacity clip p)
    (p := p) (clip := clip) (by omega) (by omega)
  unfold MirPaidAgreement14.Agrees at agrees
  rw [trace.journal,Journal.erase_walk,agrees]
  apply observe_follow
  simp [nativeValues,NativeDomain14.values,fullRead,value]

end RegexRel.SourceMatch.Trust.NativeAlphabetJournal14
