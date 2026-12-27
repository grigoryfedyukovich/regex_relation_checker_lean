module

public import RegexRel.SourceMatch.Trust.MirPaidClassWalk14
public import RegexRel.SourceMatch.Trust.ClassLivePublication

/-! Online closing phases. A logical copy/sort/reserve/release journal
guards the actual typed domain construction. Each demanded interval is
emitted into the live output vector only after its simultaneous-byte
request. No completed result list is used to compute push requests. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassPublish14

open MirPaid14 (Exec Meter lift)
open MirPaidClassUnion14 (State)
open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (Ref fresh read borrow)
open MirVectorLoans14 (append moveOut nextItem)
open MirInterval14 (U32)
open ClassPublicationTimeline (Stage domainSlots pushSlots)
open ClassUnionStorage (pushCapacity)
open ParserClassTimeline (Cut)

def request (cursor : Nat) (stage : Stage) (slots : Nat) : Cut :=
  .close cursor ⟨stage,slots⟩

def reserve (m : Meter) (cursor : Nat) (stage : Stage) (slots : Nat)
    (next : Unit → Exec α) : Exec α :=
  Journal.issue m.fails m.parents (request cursor stage slots) next

theorem reserve_stop (m : Meter) (cursor : Nat) (stage : Stage) (slots : Nat)
    (next : Unit → Exec α) (short : m.bytes < 8*slots) :
    reserve m cursor stage slots next =
      ⟨[],.error ⟨request cursor stage slots,.publish cursor :: m.parents⟩⟩ := by
  simp [reserve,Journal.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,request,
    ClassPublicationTimeline.Cut.bytes,short,Journal.context]

theorem reserve_paid (m : Meter) (cursor : Nat) (stage : Stage) (slots : Nat)
    (next : Unit → Exec α) (fits : 8*slots ≤ m.bytes) :
    reserve m cursor stage slots next = (next ()).prepend [request cursor stage slots] := by
  simp [reserve,Journal.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,request,
    ClassPublicationTimeline.Cut.bytes,Nat.not_lt.mpr fits]

def domain (m : Meter) (cursor owner raw : Nat) (mode : Alphabet) : Exec Vector :=
  let values := MirAlphabet14.scalarIntervals mode
  let n := values.length
  reserve m cursor .copyDomain (raw+n) fun _ =>
    let input := fresh owner values
    reserve m cursor .sortDomain (raw+n) fun _ =>
      MirPaid14.bind (lift (MirNormalizationEntry14.sortCell input)) fun sorted =>
      MirPaid14.bind (lift (MirNormalizationEntry14.lengthCell sorted)) fun (measured,count) =>
      reserve m cursor .reserveDomain (raw+n+count) fun _ =>
        MirPaid14.bind (lift (moveOut measured)) fun (_,items) =>
        MirPaid14.bind (lift (MirNormalizationLoop14.run (items.length+1)
          (fresh (owner+2) items) (fresh (owner+1) []))) fun normalized =>
        reserve m cursor .releaseInput (raw+n) fun _ =>
          MirPaid14.pure (fresh (owner+3) normalized.value)

theorem domain_count (mode : Alphabet) : (MirAlphabet14.scalarIntervals mode).length = domainSlots mode := by
  cases mode <;> rfl

theorem domain_copy_stop (m : Meter) (cursor owner raw : Nat) (mode : Alphabet)
    (short : m.bytes < 8*(raw+domainSlots mode)) :
    domain m cursor owner raw mode =
      ⟨[],.error ⟨request cursor .copyDomain (raw+domainSlots mode),.publish cursor :: m.parents⟩⟩ := by
  unfold domain
  rw [reserve_stop _ _ _ _ _ (by simpa only [domain_count] using short),domain_count]

def domainTrace (cursor raw : Nat) (mode : Alphabet) : List Cut :=
  let n := domainSlots mode
  [request cursor .copyDomain (raw+n),request cursor .sortDomain (raw+n),
    request cursor .reserveDomain (raw+n+n),request cursor .releaseInput (raw+n)]

theorem domain_exact (m : Meter) (cursor owner raw : Nat) (mode : Alphabet) :
    domain m cursor owner raw mode =
      Journal.walk m.fails m.parents (domainTrace cursor raw mode) fun _ =>
        MirPaid14.pure (fresh (owner+3) (MirAlphabet14.scalarIntervals mode)) := by
  let values := MirAlphabet14.scalarIntervals mode
  let input := fresh owner values
  let sorted := MirNormalizationEntry14.sortedCell input values
  let measured := MirNormalizationEntry14.measuredCell sorted
  have sortEq : MirNormalizationEntry14.sortCell input = some sorted :=
    MirNormalizationEntry14.sort_cell_exact input values rfl rfl
  have lenEq : MirNormalizationEntry14.lengthCell sorted = some (measured,values.length) := by
    rw [MirNormalizationEntry14.length_exact sorted (MirNormalizationEntry14.sorted values) rfl rfl]
    simp [MirNormalizationEntry14.sorted,measured]
  have moveEq : moveOut measured = some (MirVectorLoans14.moved measured,MirNormalizationEntry14.sorted values) :=
    MirVectorLoans14.move_exact measured _ rfl rfl
  let items := MirNormalizationEntry14.sorted values
  obtain ⟨receipt,ran,finished⟩ := MirNormalizationLoop14.run_exact
    (fresh (owner+2) items) (fresh (owner+1) []) items [] rfl rfl rfl rfl
  have returned : receipt.value = values := finished.1.trans (MirAlphabet14.normalized_words mode)
  unfold domain domainTrace
  change reserve m cursor .copyDomain (raw+values.length) _ = _
  rw [← domain_count mode]
  simp only [Journal.walk]
  congr 1
  funext u
  congr 1
  funext u
  change MirPaid14.bind (lift (MirNormalizationEntry14.sortCell input)) _ = _
  rw [sortEq,MirPaid14.lift_some,lenEq,MirPaid14.lift_some]
  congr 1
  funext u
  change MirPaid14.bind (lift (moveOut measured)) _ = _
  rw [moveEq,MirPaid14.lift_some]
  change MirPaid14.bind (lift (MirNormalizationLoop14.run (items.length+1)
    (fresh (owner+2) items) (fresh (owner+1) []))) _ = _
  rw [ran,MirPaid14.lift_some,returned]
  rfl

theorem domain_agrees (m : Meter) (cursor owner raw : Nat) (mode : Alphabet) :
    MirPaidAgreement14.Agrees m (domain m cursor owner raw mode)
      ⟨domainTrace cursor raw mode,some (fresh (owner+3) (MirAlphabet14.scalarIntervals mode))⟩ := by
  unfold MirPaidAgreement14.Agrees
  rw [domain_exact,Journal.erase_walk]
  rfl

/-- Push count is obtained from the actual initialized slots. The
checked Interval constructor and typed vector append are inside emit. -/
def emit (m : Meter) (cursor raw domain : Nat) (out : Vector) (lo hi : U32) : Exec Vector :=
  if out.loans.isEmpty then
    match out.contents with
    | none => lift none
    | some xs => reserve m cursor (.push xs.length) (raw+domain+pushSlots xs.length)
        (fun _ => lift (MirSubtract14.emit out lo hi))
  else lift none

theorem emit_stop (m : Meter) (cursor raw domain : Nat) (out : Vector) (lo hi : U32)
    (xs : List WordInterval) (free : out.loans = []) (items : out.contents = some xs)
    (short : m.bytes < 8*(raw+domain+pushSlots xs.length)) :
    emit m cursor raw domain out lo hi =
      ⟨[],.error ⟨request cursor (.push xs.length) (raw+domain+pushSlots xs.length),
        .publish cursor :: m.parents⟩⟩ := by
  simp only [emit,free,List.isEmpty_nil,↓reduceIte,items]
  exact reserve_stop _ _ _ _ _ short

theorem emit_paid (m : Meter) (cursor raw domain : Nat) (out : Vector) (lo hi : U32)
    (xs : List WordInterval) (free : out.loans = []) (items : out.contents = some xs)
    (ordered : lo.val ≤ hi.val) (fits : 8*(raw+domain+pushSlots xs.length) ≤ m.bytes) :
    emit m cursor raw domain out lo hi =
      ⟨[request cursor (.push xs.length) (raw+domain+pushSlots xs.length)],
        .ok (some (MirVectorLoans14.appended out xs ⟨lo,hi⟩))⟩ := by
  simp only [emit,free,List.isEmpty_nil,↓reduceIte,items]
  rw [reserve_paid _ _ _ _ _ fits,MirSubtract14.emit_exact out lo hi xs ordered free items]
  rfl

theorem emit_borrowed (m : Meter) (cursor raw domain : Nat) (out : Vector) (lo hi : U32)
    (k : MirBorrow14.Kind) : emit m cursor raw domain (MirBorrow14.push out k) lo hi = lift none := rfl

def intersection (m : Meter) (cursor raw domain : Nat) (xs ys : List WordInterval) :
    Nat → Nat → Nat → Vector → Exec Vector
  | 0,_,_,_ => lift none
  | n+1,i,j,out => do
    if i < xs.length ∧ j < ys.length then
      let a ← lift xs[i]?
      let b ← lift ys[j]?
      let common := MirIntersect14.common a b
      let next ← if common.lo.val ≤ common.hi.val then emit m cursor raw domain out common.lo common.hi
        else MirPaid14.pure out
      if a.hi.val < b.hi.val then
        if i+1 < 2^64 then intersection m cursor raw domain xs ys n (i+1) j next else lift none
      else
        if j+1 < 2^64 then intersection m cursor raw domain xs ys n i (j+1) next else lift none
    else return out

def remaining (m : Meter) (cursor raw domain : Nat) (out : Vector) (cur ending : U32) : Exec Vector :=
  if cur.val ≤ ending.val then emit m cursor raw domain out cur ending else MirPaid14.pure out

def before (m : Meter) (cursor raw domain : Nat) (out : Vector) (cur : U32)
    (removed : WordInterval) : Exec Vector :=
  if cur.val < removed.lo.val then
    if 0 < removed.lo.val then emit m cursor raw domain out cur (MirSubtract14.predecessor removed.lo)
    else lift none
  else MirPaid14.pure out

def scan (m : Meter) (cursor raw domain : Nat) : Nat → Vector → Vector → U32 → U32 → Exec Vector
  | 0,_,_,_,_ => lift none
  | n+1,it,out,cur,ending => do
    let (tail,item) ← lift (nextItem it)
    match item with
    | none => remaining m cursor raw domain out cur ending
    | some removed =>
      if removed.hi.val < cur.val ∨ ending.val < removed.lo.val then
        scan m cursor raw domain n tail out cur ending
      else
        let acc ← before m cursor raw domain out cur removed
        let next := MirSubtract14.nextCursor cur removed
        if ending.val < next.val then return acc
        else scan m cursor raw domain n tail acc next ending

def subtraction (m : Meter) (cursor raw domain : Nat) (removed : List WordInterval) :
    Nat → Vector → Vector → Exec Vector
  | 0,_,_ => lift none
  | n+1,it,out => do
    let (tail,item) ← lift (nextItem it)
    match item with
    | none => return out
    | some source =>
      let inner := fresh (max tail.owner out.owner+1) removed
      let after ← scan m cursor raw domain (removed.length+1) inner out source.lo source.hi
      subtraction m cursor raw domain removed n tail after

structure Published where
  domainDead : Vector
  resultDead : Vector
  accumulatorDead : Vector
  value : List WordInterval

def publishResult (m : Meter) (cursor raw : Nat) (acc domain : Vector)
    (ar dr : Ref) (out : Vector) : Exec Published := do
  let xs ← lift out.contents
  let slots := pushCapacity xs.length
  reserve m cursor .releaseDomain (raw+slots) fun _ => do
    let deadDomain ← lift (MirAlphabet14.dropTemporary domain dr)
    reserve m cursor .moveToExpr (raw+slots) fun _ => do
      let (deadOut,value) ← lift (moveOut out)
      reserve m cursor .releaseAccumulator slots fun _ => do
        let deadAcc ← lift (MirAlphabet14.dropTemporary acc ar)
        return ⟨deadDomain,deadOut,deadAcc,value.reverse⟩

def endTrace (cursor raw count : Nat) : List Cut :=
  let slots := pushCapacity count
  [request cursor .releaseDomain (raw+slots),request cursor .moveToExpr (raw+slots),
    request cursor .releaseAccumulator slots]

theorem finish_exact (m : Meter) (cursor raw domOwner accOwner : Nat)
    (domWords accWords xs : List WordInterval) (out : Vector)
    (free : out.loans = []) (items : out.contents = some xs) :
    publishResult m cursor raw (MirBorrow14.push (fresh accOwner accWords) .shared)
      (MirBorrow14.push (fresh domOwner domWords) .shared)
      (MirBorrow14.handle (fresh accOwner accWords) .shared)
      (MirBorrow14.handle (fresh domOwner domWords) .shared) out =
      Journal.walk m.fails m.parents (endTrace cursor raw xs.length) fun _ =>
        MirPaid14.pure ⟨{fresh domOwner domWords with next := 1,epoch := 1,contents := none},
          MirVectorLoans14.moved out,{fresh accOwner accWords with next := 1,epoch := 1,contents := none},xs.reverse⟩ := by
  unfold publishResult endTrace
  change MirPaid14.bind (lift out.contents) _ = _
  rw [items,MirPaid14.lift_some]
  simp only [Journal.walk]
  congr 1
  funext u
  change MirPaid14.bind (lift (MirAlphabet14.dropTemporary _ _)) _ = _
  rw [MirAlphabet14.drop_exact,MirPaid14.lift_some]
  congr 1
  funext u
  change MirPaid14.bind (lift (moveOut out)) _ = _
  rw [MirVectorLoans14.move_exact out xs free items,MirPaid14.lift_some]
  congr 1
  funext u
  change MirPaid14.bind (lift (MirAlphabet14.dropTemporary _ _)) _ = _
  rw [MirAlphabet14.drop_exact,MirPaid14.lift_some]
  rfl

theorem finish_agrees (m : Meter) (cursor raw domOwner accOwner : Nat)
    (domWords accWords xs : List WordInterval) (out : Vector)
    (free : out.loans = []) (items : out.contents = some xs) :
    MirPaidAgreement14.Agrees m
      (publishResult m cursor raw (MirBorrow14.push (fresh accOwner accWords) .shared)
        (MirBorrow14.push (fresh domOwner domWords) .shared)
        (MirBorrow14.handle (fresh accOwner accWords) .shared)
        (MirBorrow14.handle (fresh domOwner domWords) .shared) out)
      ⟨endTrace cursor raw xs.length,some
        ⟨{fresh domOwner domWords with next := 1,epoch := 1,contents := none},
          MirVectorLoans14.moved out,{fresh accOwner accWords with next := 1,epoch := 1,contents := none},xs.reverse⟩⟩ := by
  unfold MirPaidAgreement14.Agrees
  rw [finish_exact _ _ _ _ _ _ _ _ _ free items,Journal.erase_walk]
  rfl

theorem push_agrees (m : Meter) (cursor raw domain : Nat) (out : Vector) (lo hi : U32)
    (xs : List WordInterval) (free : out.loans = []) (items : out.contents = some xs)
    (ordered : lo.val ≤ hi.val) :
    MirPaidAgreement14.Agrees m (emit m cursor raw domain out lo hi)
      ⟨[request cursor (.push xs.length) (raw+domain+pushSlots xs.length)],
        some (MirVectorLoans14.appended out xs ⟨lo,hi⟩)⟩ := by
  unfold MirPaidAgreement14.Agrees
  by_cases short : m.bytes < 8*(raw+domain+pushSlots xs.length)
  · rw [emit_stop _ _ _ _ _ _ _ _ free items short]
    simp [ClassLiveReceipt.follow,ClassLiveReceipt.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,
      request,ClassPublicationTimeline.Cut.bytes,short,Journal.Receipt.erase,ClassLiveReceipt.Receipt.stop]
  · rw [emit_paid _ _ _ _ _ _ _ _ free items ordered (Nat.le_of_not_gt short)]
    simp [ClassLiveReceipt.follow,ClassLiveReceipt.issue,MirPaid14.Meter.fails,ParserClassTimeline.denied,
      request,ClassPublicationTimeline.Cut.bytes,short,Journal.Receipt.erase,
      ClassLiveReceipt.Receipt.pure,ClassLiveReceipt.Receipt.prepend]

def run (m : Meter) (code : ClassCompilation.Program) (cursor owner : Nat)
    (mode : Alphabet) (invert : Bool) (s : State) : Exec Published := do
  let (ar,acc) ← lift (borrow (fresh owner s.words) .shared)
  let dom ← domain m cursor (owner+1) s.capacity mode
  let (dr,owned) ← lift (borrow dom .shared)
  let raw ← lift (read acc ar)
  let domainWords ← lift (read owned dr)
  let action ← lift (ClassLivePublication.action code invert)
  let out := fresh (owner+6) []
  let d := domainSlots mode
  let result ← match action with
    | .clip => intersection m cursor s.capacity d raw domainWords (raw.length+domainWords.length+1) 0 0 out
    | .complement =>
      subtraction m cursor s.capacity d raw (domainWords.length+1) (fresh (owner+5) domainWords) out
  publishResult m cursor s.capacity acc owned ar dr result

end RegexRel.SourceMatch.Trust.MirPaidClassPublish14
