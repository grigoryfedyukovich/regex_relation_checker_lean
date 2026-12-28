module

public import RegexRel.SourceMatch.Trust.NativePlacementPayMeter14
public import RegexRel.SourceMatch.Trust.NativeDotCaller14
public import RegexRel.SourceMatch.Trust.NativeAlphabetCost14
public import RegexRel.SourceMatch.Trust.NativeAlphabetHeld14

/-! Account for the payload allocations of the pinned dot caller. The
empty result header occupies model address space without allocating a payload. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePlacementPay14

open NativePlacementPayMeter14 (Request Receipt Exec gate lift reject)
open NativeDomainOwners14 (State Storage Returned borrowLocalFrom ownLocal)
open NativeDotGrowth14 (Prepared)
open NativeLoan14 (Place Pointer)
open NativeSuffix14 (Fence Space header data nextIndex endAddress)
open NativeHeapGuard14 (Valid)
open NativeDotDomain14 (layout destIndex mark)
open NativeFrame14 (Stack)
open NativeSetCall14 (Value)

inductive Checkpoint where
  | entry (state : State)
  | copied (state : State) (source : Place)
  | domain (state : State) (domain : Place)
  | borrowed (state : State) (frame : Stack Value) (left : Pointer)
  | operands (state : State) (frame : Stack Value) (left right : Pointer)
  | growth (prepared : Prepared)

def storageRequest (line : Nat) (s : State) (t : Storage) : Request :=
  ⟨line, t.header, s.owners.nextId, 0, t.data, t.capacity, 4⟩

def copyRequest (s : State) (mode : Alphabet) (index : Nat) : Request :=
  storageRequest 29900 s (layout mode index).scratch

def domainRequest (s : State) (mode : Alphabet) (index count : Nat) : Request :=
  storageRequest 29609 s {(layout mode index).domain with capacity := count}

def newlineRequest (s : State) (index : Nat) : Request :=
  storageRequest 29446 s (NativeDotOperands14.storage index)

def growthRequest (p : Prepared) (a : NativeGrow14.Allocation) : Request :=
  ⟨30623, p.result.address, p.result.id, p.growth.slot.region.epoch + 1, a.data, a.capacity, 4⟩

/-- The normalizer's capacity is the measured sorted length. -/
def domain (s : State) (mode : Alphabet) (index : Nat) : Exec Checkpoint (State × Place) :=
  NativePlacementPayMeter14.bind
    (gate (.entry s) (copyRequest s mode index) fun _ => NativeAlphabetCost14.copy s mode index)
    fun (scratch, source) =>
      match NativeAlphabetCost14.measure scratch source with
      | none => reject (.copied scratch source)
      | some count =>
        gate (.copied scratch source) (domainRequest scratch mode index count) fun _ =>
          if count = (layout mode index).domain.capacity then
            NativeAlphabetCost14.finish scratch source mode index
          else none

def singleton (s : State) (d : Place) (index : Nat) :
    Exec Checkpoint (State × Stack Value × Pointer × Pointer) :=
  NativePlacementPayMeter14.bind
    (lift (.domain s d) fun _ => borrowLocalFrom s (NativeEarlyDot14.start d) 3 7)
    fun (borrowed, frame, left) =>
      let checkpoint := Checkpoint.borrowed borrowed frame left
      NativePlacementPayMeter14.bind
        (gate checkpoint (newlineRequest borrowed index) fun _ =>
          NativeDomainOwners14.makeNewline borrowed (NativeDotOperands14.storage index) d)
        fun (both, newline) =>
          lift checkpoint fun _ => do
            let frame ← ownLocal frame 9 newline
            let (ready, args, right) ← borrowLocalFrom both frame 9 8
            return (ready, args, left, right)

def prepare (s : State) (stack : Stack Value) (left right : Pointer)
    (kept : List Place) (limit : Nat) (mode : Alphabet) : Exec Checkpoint Prepared :=
  let index := NativeDotCaller14.dest limit mode
  lift (.operands s stack left right) fun _ =>
    NativeDotGrowth14.prepare s stack kept (header index)
      (NativeGrowSuffix14.plan (data index) (NativeDotPlan14.upper mode) 0)

/-- Pass the existing growth meter just the debit approved for the
first push. -/
def grow (p : Prepared) : Exec Checkpoint Returned :=
  match p.growth.plan with
  | [] => reject (.growth p)
  | a :: _ =>
    let request := growthRequest p a
    if NativePaidGrowth14.quote p.operands p.growth = some request.bytes then
      gate (.growth p) request fun _ => NativeDotReturn14.run p request.bytes
    else reject (.growth p)

def run (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (newline : Bool) : Exec Checkpoint Returned :=
  NativePlacementPayMeter14.bind (domain s mode (nextIndex limit)) fun (made, d) =>
    if newline then NativePlacementPayMeter14.pure ⟨made, NativeDotSkip14.frame d, d, 8⟩
    else
      NativePlacementPayMeter14.bind (singleton made d (NativeDotCaller14.single limit mode))
        fun (ready, stack, left, right) =>
          NativePlacementPayMeter14.bind (prepare ready stack left right kept limit mode) grow

private theorem domain_conserves (s : State) (mode : Alphabet) (index funds : Nat) :
    (domain s mode index funds).conserves funds := by
  apply NativePlacementPayMeter14.bind_conserves (NativePlacementPayMeter14.gate_conserves ..)
  rintro ⟨scratch, source⟩ remaining
  cases measured : NativeAlphabetCost14.measure scratch source with
  | none => simpa only [measured] using (NativePlacementPayMeter14.reject_conserves
      (α := State × Place) (Checkpoint.copied scratch source) remaining)
  | some count =>
    simpa only [measured] using (NativePlacementPayMeter14.gate_conserves
      (Checkpoint.copied scratch source) (domainRequest scratch mode index count) (fun _ =>
        if count = (layout mode index).domain.capacity then
          NativeAlphabetCost14.finish scratch source mode index else none) remaining)


private theorem singleton_conserves (s : State) (d : Place) (index funds : Nat) :
    (singleton s d index funds).conserves funds := by
  apply NativePlacementPayMeter14.bind_conserves (NativePlacementPayMeter14.lift_conserves ..)
  rintro ⟨borrowed, frame, left⟩ remaining
  apply NativePlacementPayMeter14.bind_conserves (NativePlacementPayMeter14.gate_conserves ..)
  rintro ⟨both, newline⟩ balance
  exact NativePlacementPayMeter14.lift_conserves ..

private theorem grow_conserves (p : Prepared) (funds : Nat) :
    (grow p funds).conserves funds := by
  cases plan : p.growth.plan with
  | nil => simpa only [grow, plan] using
      (NativePlacementPayMeter14.reject_conserves (α := Returned) (Checkpoint.growth p) funds)
  | cons a rest =>
    simp only [grow, plan]
    split
    · exact NativePlacementPayMeter14.gate_conserves ..
    · exact NativePlacementPayMeter14.reject_conserves ..

theorem conserves (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (newline : Bool) (funds : Nat) :
    (run s kept limit mode newline funds).conserves funds := by
  apply NativePlacementPayMeter14.bind_conserves (domain_conserves ..)
  rintro ⟨made, d⟩ remaining
  cases newline
  · exact NativePlacementPayMeter14.bind_conserves (singleton_conserves ..) fun _ _ =>
      NativePlacementPayMeter14.bind_conserves (NativePlacementPayMeter14.lift_conserves ..)
        grow_conserves
  · exact NativePlacementPayMeter14.pure_conserves ..

theorem domain_copy_denied (s : State) (mode : Alphabet) (index funds : Nat)
    (short : funds < (copyRequest s mode index).bytes) :
    domain s mode index funds = ⟨[], funds, .error (.denied (.entry s) (copyRequest s mode index))⟩ := by
  exact NativePlacementPayMeter14.bind_stopped (NativePlacementPayMeter14.gate_denied _ short)

theorem domain_reserve_denied {s scratch : State} {source : Place} {mode : Alphabet}
    {index count funds : Nat} (copied : NativeAlphabetCost14.copy s mode index = some (scratch, source))
    (measured : NativeAlphabetCost14.measure scratch source = some count)
    (first : (copyRequest s mode index).bytes ≤ funds)
    (short : funds - (copyRequest s mode index).bytes < (domainRequest scratch mode index count).bytes) :
    domain s mode index funds = ⟨[copyRequest s mode index], funds - (copyRequest s mode index).bytes,
      .error (.denied (.copied scratch source) (domainRequest scratch mode index count))⟩ := by
  unfold domain
  rw [NativePlacementPayMeter14.bind_accepted (NativePlacementPayMeter14.gate_accepted first copied)]
  simp only [measured, NativePlacementPayMeter14.gate_denied _ short]
  rfl

def domainRequests (s scratch : State) (mode : Alphabet) (index : Nat) : List Request :=
  [copyRequest s mode index, domainRequest scratch mode index (NativeDotDomain14.capacity mode)]

theorem domain_accepted {s scratch made : State} {source d : Place} {mode : Alphabet}
    {index funds : Nat} (staged : NativeAlphabetCost14.Staged s made mode index d scratch source)
    (enough : ((domainRequests s scratch mode index).map Request.bytes).sum ≤ funds) :
    domain s mode index funds =
      ⟨domainRequests s scratch mode index, funds - ((domainRequests s scratch mode index).map Request.bytes).sum,
        .ok (made, d)⟩ := by
  have costs : (copyRequest s mode index).bytes +
      (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).bytes ≤ funds := by
    simpa [domainRequests] using enough
  have first : (copyRequest s mode index).bytes ≤ funds := by omega
  have second : (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).bytes ≤
      funds - (copyRequest s mode index).bytes := by omega
  unfold domain
  rw [NativePlacementPayMeter14.bind_accepted
    (NativePlacementPayMeter14.gate_accepted first staged.copied)]
  simp only [staged.measured]
  have finished : (if NativeDotDomain14.capacity mode = (layout mode index).domain.capacity then
      NativeAlphabetCost14.finish scratch source mode index else none) = some (made, d) := by
    rw [ite_eq_left (show NativeDotDomain14.capacity mode = (layout mode index).domain.capacity from rfl)]
    exact staged.finished
  rw [NativePlacementPayMeter14.gate_accepted second finished]
  simp [NativePlacementPayMeter14.Receipt.prepend, domainRequests, Nat.sub_sub]

theorem singleton_denied {s borrowed : State} {d : Place} {frame : Stack Value} {left : Pointer}
    {index funds : Nat} (borrowedState : borrowLocalFrom s (NativeEarlyDot14.start d) 3 7 =
      some (borrowed, frame, left))
    (short : funds < (newlineRequest borrowed index).bytes) :
    singleton s d index funds = ⟨[], funds,
      .error (.denied (.borrowed borrowed frame left) (newlineRequest borrowed index))⟩ := by
  unfold singleton
  simp only [NativePlacementPayMeter14.bind, NativePlacementPayMeter14.lift, borrowedState,
    NativePlacementPayMeter14.gate_denied _ short]
  rfl

theorem grow_quote {before : State} {kept : List Place} {mode : Alphabet} {index : Nat}
    {p : Prepared} (admitted : NativeDotPlan14.Admitted before kept mode index p) :
    NativePaidGrowth14.quote p.operands p.growth = some 32 := by
  obtain ⟨first, _, _, _, _, pushed, charge, _, _⟩ := NativeDotPrice14.first admitted
  rw [NativePaidGrowth14.quote_eq p.operands p.growth first, pushed, Option.map_some, charge]

theorem grow_denied {before : State} {kept : List Place} {mode : Alphabet} {index : Nat}
    {p : Prepared} (admitted : NativeDotPlan14.Admitted before kept mode index p)
    {funds : Nat} (short : funds < 32) :
    grow p funds = ⟨[], funds, .error (.denied (.growth p) (growthRequest p ⟨data index, 4⟩))⟩ := by
  simp only [grow, NativeDotPrice14.bank admitted, grow_quote admitted]
  rw [ite_eq_left (show some 32 = some (growthRequest p ⟨data index, 4⟩).bytes from rfl)]
  exact NativePlacementPayMeter14.gate_denied _ short

theorem grow_accepted {before : State} {kept : List Place} {mode : Alphabet} {index : Nat}
    {p : Prepared} (admitted : NativeDotPlan14.Admitted before kept mode index p)
    {out : Returned} {funds : Nat} (enough : 32 ≤ funds)
    (ran : NativeDotReturn14.run p 32 = some out) :
    grow p funds = ⟨[growthRequest p ⟨data index, 4⟩], funds - 32, .ok out⟩ := by
  simp only [grow, NativeDotPrice14.bank admitted, grow_quote admitted]
  rw [ite_eq_left (show some 32 = some (growthRequest p ⟨data index, 4⟩).bytes from rfl)]
  exact NativePlacementPayMeter14.gate_accepted enough ran


theorem run_copy_denied {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    {newline : Bool} {funds : Nat} (short : funds < (copyRequest s mode (nextIndex limit)).bytes) :
    run s kept limit mode newline funds =
      ⟨[], funds, .error (.denied (.entry s) (copyRequest s mode (nextIndex limit)))⟩ :=
  NativePlacementPayMeter14.bind_stopped (domain_copy_denied s mode (nextIndex limit) funds short)

theorem run_reserve_denied {s scratch : State} {source : Place} {kept : List Place}
    {limit : Nat} {mode : Alphabet} {newline : Bool} {count funds : Nat}
    (copied : NativeAlphabetCost14.copy s mode (nextIndex limit) = some (scratch, source))
    (measured : NativeAlphabetCost14.measure scratch source = some count)
    (first : (copyRequest s mode (nextIndex limit)).bytes ≤ funds)
    (short : funds - (copyRequest s mode (nextIndex limit)).bytes <
      (domainRequest scratch mode (nextIndex limit) count).bytes) :
    run s kept limit mode newline funds =
      ⟨[copyRequest s mode (nextIndex limit)], funds - (copyRequest s mode (nextIndex limit)).bytes,
        .error (.denied (.copied scratch source) (domainRequest scratch mode (nextIndex limit) count))⟩ :=
  NativePlacementPayMeter14.bind_stopped (domain_reserve_denied copied measured first short)

theorem copy_live {s scratch : State} {source : Place} {mode : Alphabet} {index : Nat}
    (copied : NativeAlphabetCost14.copy s mode index = some (scratch, source)) :
    source = ⟨(copyRequest s mode index).header, (copyRequest s mode index).owner, 0⟩ ∧
      NativeNormalize14.registered scratch.owners source = some ((layout mode index).scratch.region s) ∧
      scratch.owners.nextId = s.owners.nextId + 1 := by
  unfold NativeAlphabetCost14.copy at copied
  obtain ⟨⟨place, reserved⟩, allocated, copied⟩ := Option.bind_eq_some_iff.mp copied
  obtain ⟨_, _, copied⟩ := Option.bind_eq_some_iff.mp copied
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp copied
  cases same
  obtain ⟨_, location, reg, _, _⟩ := NativeDomainOwners14.reserve_spec allocated
  have count : reserved.owners.nextId = s.owners.nextId + 1 := by
    unfold NativeDomainOwners14.reserve at allocated
    split at allocated
    · contradiction
    · obtain ⟨⟨_, memory⟩, ran, equal⟩ := Option.bind_eq_some_iff.mp allocated
      cases equal
      exact (NativeLoan14.allocate_spec ran).2.2.2.1
  exact ⟨location, reg, count⟩

theorem requests_exact {s scratch made : State} {source d : Place} {mode : Alphabet} {index : Nat}
    (dom : NativeDotDomain14.Receipt s kept mode index made d)
    (staged : NativeAlphabetCost14.Staged s made mode index d scratch source) :
    d = ⟨(domainRequest scratch mode index (NativeDotDomain14.capacity mode)).header,
      (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).owner, 0⟩ ∧
    NativeNormalize14.registered made.owners d = some
      ⟨(domainRequest scratch mode index (NativeDotDomain14.capacity mode)).owner, 0,
       (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).data,
       (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).capacity, true⟩ ∧
    (copyRequest s mode index).endpoint =
      (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).header ∧
    (domainRequest scratch mode index (NativeDotDomain14.capacity mode)).endpoint = mark mode index := by
  have count := (copy_live staged.copied).2.2
  exact ⟨by simpa [domainRequest, storageRequest, layout, NativeDotDomain14.storage, count] using dom.place,
    by simpa [domainRequest, storageRequest, layout, NativeDotDomain14.storage, count] using dom.region,
    (NativeDotDomain14.consecutive mode index).symm, rfl⟩

theorem true_return {s : State} {kept : List Place} {mode : Alphabet}
    {limit funds : Nat} (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : mark mode (nextIndex limit) ≤ 2^64)
    (enough : 16 * NativeDotDomain14.capacity mode ≤ funds) :
    ∃ scratch source out, NativeAlphabetCost14.Staged s out.state mode (nextIndex limit) out.result scratch source ∧
      NativeDotSkip14.ReturnReceipt s kept mode (nextIndex limit) out ∧
      run s kept limit mode true funds =
        ⟨domainRequests s scratch mode (nextIndex limit), funds - 16 * NativeDotDomain14.capacity mode, .ok out⟩ := by
  obtain ⟨made, d, ran, receipt⟩ := NativeDotDomain14.succeeds valid fence
    (NativeSuffix14.nextIndex_above limit) (NativeSuffix14.nextIndex_positive limit) space
  obtain ⟨scratch, source, staged⟩ := NativeAlphabetCost14.staged ran
  have price : ((domainRequests s scratch mode (nextIndex limit)).map Request.bytes).sum =
      16 * NativeDotDomain14.capacity mode := by
    simp only [domainRequests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      copyRequest, domainRequest, Request.bytes, storageRequest, layout, NativeDotDomain14.storage]
    omega
  have pay := domain_accepted (funds := funds) staged (by rwa [price])
  refine ⟨scratch, source, ⟨made, NativeDotSkip14.frame d, d, 8⟩, staged,
    ⟨receipt, NativeDotSkip14.not_mem valid receipt, rfl, rfl, receipt.value⟩, ?_⟩
  unfold run
  rw [NativePlacementPayMeter14.bind_accepted pay, price]
  simp [NativePlacementPayMeter14.pure, NativePlacementPayMeter14.Receipt.prepend]

/-- Invert the real source ordering. The first loan is live in the
singleton allocation checkpoint and the next loan is installed after it. -/
structure SingletonSteps (made : State) (d : Place) (index : Nat)
    (ready : State) (args : Stack Value) (left right : Pointer) (borrowed : State)
    (frame : Stack Value) : Prop where
  loan : borrowLocalFrom made (NativeEarlyDot14.start d) 3 7 = some (borrowed, frame, left)
  finish : ∃ both newline initialized,
    NativeDomainOwners14.makeNewline borrowed (NativeDotOperands14.storage index) d = some (both, newline) ∧
    ownLocal frame 9 newline = some initialized ∧
    borrowLocalFrom both initialized 9 8 = some (ready, args, right)

theorem singleton_steps {s made ready : State} {d : Place} {mode : Alphabet}
    {domainIndex index : Nat} {args : Stack Value} {left right : Pointer}
    (dom : NativeDomainOwners14.make s (layout mode domainIndex) mode none = some (made, d))
    (ran : NativeDotState14.arguments s (layout mode domainIndex) (NativeDotOperands14.storage index) mode =
      some (ready, args, left, right)) :
    ∃ borrowed frame, SingletonSteps made d index ready args left right borrowed frame := by
  unfold NativeDotState14.arguments at ran
  rw [dom] at ran
  simp only [Bind.bind, Option.bind_some] at ran
  obtain ⟨⟨both, argumentFrame, loan, newline⟩, first, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨last, final, reference⟩, second, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  unfold NativeEarlyDot14.prepare at first
  obtain ⟨⟨borrowed, frame, loan⟩, madeLoan, first⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨⟨withNewline, place⟩, madeNewline, first⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨occupied, initialized, same⟩ := Option.bind_eq_some_iff.mp first
  cases same
  exact ⟨borrowed, frame, madeLoan, both, newline, argumentFrame, madeNewline, initialized, second⟩

theorem singleton_accepted {made ready borrowed : State} {d : Place} {index funds : Nat}
    {args frame : Stack Value} {left right : Pointer}
    (steps : SingletonSteps made d index ready args left right borrowed frame)
    (enough : 8 ≤ funds) :
    singleton made d index funds =
      ⟨[newlineRequest borrowed index], funds - 8, .ok (ready, args, left, right)⟩ := by
  obtain ⟨both, newline, initialized, madeNewline, filled, rightLoan⟩ := steps.finish
  simp [singleton, NativePlacementPayMeter14.bind, NativePlacementPayMeter14.lift,
    steps.loan, NativePlacementPayMeter14.gate,
    show (newlineRequest borrowed index).bytes = 8 from rfl, enough, madeNewline, filled, rightLoan,
    NativePlacementPayMeter14.Receipt.prepend]


structure Stages where
  scratch : State
  source : Place
  made : State
  domain : Place
  borrowed : State
  earlyFrame : Stack Value
  ready : State
  arguments : Stack Value
  left : Pointer
  right : Pointer
  prepared : Prepared

structure Derived (s : State) (kept : List Place) (limit : Nat) (mode : Alphabet)
    (steps : Stages) : Prop where
  domain : NativeDotDomain14.Receipt s kept mode (nextIndex limit) steps.made steps.domain
  staged : NativeAlphabetCost14.Staged s steps.made mode (nextIndex limit) steps.domain steps.scratch steps.source
  edges : SingletonSteps steps.made steps.domain (NativeDotCaller14.single limit mode)
    steps.ready steps.arguments steps.left steps.right steps.borrowed steps.earlyFrame
  caller : ∃ before, NativeDotCaller14.Prefix s kept limit mode steps.prepared before
  prepareResult : NativeDotGrowth14.prepare steps.ready steps.arguments kept
    (header (NativeDotCaller14.dest limit mode))
    (NativeGrowSuffix14.plan (data (NativeDotCaller14.dest limit mode)) (NativeDotPlan14.upper mode) 0) =
      some steps.prepared

theorem derive {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : NativeDotCaller14.bound limit mode < 2^63) :
    ∃ steps, Derived s kept limit mode steps := by
  obtain ⟨domainSpace, singletonSpace⟩ := NativeDotCaller14.room space
  obtain ⟨made, d, built, dom⟩ := NativeDotDomain14.succeeds valid fence
    (NativeSuffix14.nextIndex_above limit) (NativeSuffix14.nextIndex_positive limit) domainSpace
  obtain ⟨scratch, source, staged⟩ := NativeAlphabetCost14.staged built
  obtain ⟨ready, args, left, right, operands, both⟩ :=
    NativeDotOperands14.succeeds built dom.heap dom.fence dom.owned (NativeDotSkip14.not_mem valid dom)
      (by rw [dom.counter]; omega) singletonSpace
  obtain ⟨borrowed, frame, edges⟩ := singleton_steps built operands
  obtain ⟨p, actual, caller⟩ := NativeDotCaller14.construct valid fence space
  have prepared := caller.entered
  unfold NativeDotCaller14.prepare NativeDotGrowth14.enter at prepared
  rw [operands] at prepared
  change NativeDotGrowth14.prepare ready args kept (header (NativeDotCaller14.dest limit mode))
    (NativeGrowSuffix14.plan (data (NativeDotCaller14.dest limit mode)) (NativeDotPlan14.upper mode) 0) =
     some p at prepared
  exact ⟨⟨scratch, source, made, d, borrowed, frame, ready, args, left, right, p⟩,
    dom, staged, edges, ⟨actual, caller⟩, prepared⟩


def domainCost (mode : Alphabet) : Nat := 16 * NativeDotDomain14.capacity mode

theorem domain_cost (s scratch : State) (mode : Alphabet) (index : Nat) :
    ((domainRequests s scratch mode index).map Request.bytes).sum = domainCost mode := by
  simp only [domainRequests, domainCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    copyRequest, domainRequest, Request.bytes, storageRequest, layout, NativeDotDomain14.storage]
  omega

def Stages.paidRequests (steps : Stages) (s : State) (limit : Nat) (mode : Alphabet) : List Request :=
  domainRequests s steps.scratch mode (nextIndex limit) ++
    [newlineRequest steps.borrowed (NativeDotCaller14.single limit mode)]

theorem run_singleton_denied {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    {steps : Stages} (derived : Derived s kept limit mode steps) {funds : Nat}
    (domainPaid : domainCost mode ≤ funds) (short : funds - domainCost mode < 8) :
    run s kept limit mode false funds =
      ⟨domainRequests s steps.scratch mode (nextIndex limit), funds - domainCost mode,
        .error (.denied (.borrowed steps.borrowed steps.earlyFrame steps.left)
          (newlineRequest steps.borrowed (NativeDotCaller14.single limit mode)))⟩ := by
  have paid := domain_accepted (funds := funds) derived.staged (by rwa [domain_cost])
  unfold run
  rw [NativePlacementPayMeter14.bind_accepted paid, domain_cost]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [NativePlacementPayMeter14.bind_stopped (singleton_denied derived.edges.loan short)]
  simp [NativePlacementPayMeter14.Receipt.prepend]

/-- Earlier allocations contribute their accepted prefix and leave the
exact residual payment for the growth call. -/
theorem run_growth_prefix {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    {steps : Stages} (derived : Derived s kept limit mode steps) {funds : Nat}
    (funded : domainCost mode + 8 ≤ funds) :
    run s kept limit mode false funds =
      (grow steps.prepared (funds - domainCost mode - 8)).prepend (steps.paidRequests s limit mode) := by
  have paid := domain_accepted (funds := funds) derived.staged
    (by rw [domain_cost]; omega)
  have single := singleton_accepted derived.edges
    (funds := funds - domainCost mode) (by omega)
  unfold run
  rw [NativePlacementPayMeter14.bind_accepted paid, domain_cost]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [NativePlacementPayMeter14.bind_accepted single]
  rw [NativePlacementPayMeter14.bind_accepted (show
    prepare steps.ready steps.arguments steps.left steps.right kept limit mode (funds - domainCost mode - 8) =
      ⟨[], funds - domainCost mode - 8, .ok steps.prepared⟩ by
        simp [prepare, lift, derived.prepareResult])]
  simp [Stages.paidRequests, NativePlacementPayMeter14.Receipt.prepend, List.append_assoc]

def Stages.lastRequest (steps : Stages) (limit : Nat) (mode : Alphabet) : Request :=
  growthRequest steps.prepared ⟨data (NativeDotCaller14.dest limit mode), 4⟩

theorem run_growth_denied {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    {steps : Stages} (derived : Derived s kept limit mode steps) {funds : Nat}
    (funded : domainCost mode + 8 ≤ funds) (short : funds - domainCost mode - 8 < 32) :
    run s kept limit mode false funds =
      ⟨steps.paidRequests s limit mode, funds - domainCost mode - 8,
        .error (.denied (.growth steps.prepared) (steps.lastRequest limit mode))⟩ ∧
    steps.prepared.pay (funds - domainCost mode - 8) =
      ⟨steps.prepared.growth, funds - domainCost mode - 8, 0, some (.denied 32)⟩ := by
  obtain ⟨_, caller⟩ := derived.caller
  rw [run_growth_prefix derived funded, grow_denied caller.plan short]
  exact ⟨by simp [NativePlacementPayMeter14.Receipt.prepend, Stages.lastRequest],
    NativeDotPrice14.short caller.plan short⟩

theorem false_return {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet}
    {steps : Stages} (derived : Derived s kept limit mode steps)
    (image : NativeDotReturn14.Image raw manifest) {funds : Nat}
    (enough : domainCost mode + 40 ≤ funds) :
    ∃ out, run s kept limit mode false funds =
      ⟨steps.paidRequests s limit mode ++ [steps.lastRequest limit mode],
        funds - domainCost mode - 8 - 32, .ok out⟩ ∧
      NativeDotCaller14.Post s kept limit mode out ∧
      NativeDotReturn14.Effect steps.prepared 32 out := by
  obtain ⟨_, caller⟩ := derived.caller
  have paid := (NativeDotPrice14.threshold caller.plan 32).mpr (Nat.le_refl _)
  obtain ⟨out, returned, effect, _, _⟩ := image.execution caller.plan.ready caller.sources paid
  obtain ⟨expected, ran, post, _⟩ := caller.paid image (amount := 32) (Nat.le_refl _)
  obtain ⟨growth, _, exactPay⟩ := NativeDotPrice14.paid caller.plan (amount := 32) (Nat.le_refl _)
  simp [NativeDotCaller14.run, caller.entered, exactPay, returned] at ran
  rcases ran with rfl
  refine ⟨out, ?_, post, effect⟩
  rw [run_growth_prefix derived (by omega), grow_accepted caller.plan (by omega) returned]
  rfl

/-- As with the caller's journal, physical payment can follow an earlier
execution. The trace retains its earlier accepted requests and actual
remaining balance. -/
theorem after {earlier : Exec Checkpoint State} {s : State} {used : List Request}
    {balance funds : Nat} (ran : earlier funds = ⟨used, balance, .ok s⟩)
    (kept : List Place) (limit : Nat) (mode : Alphabet) (newline : Bool) :
    NativePlacementPayMeter14.bind earlier (fun st => run st kept limit mode newline) funds =
      (run s kept limit mode newline balance).prepend used :=
  NativePlacementPayMeter14.bind_accepted ran


def rows : List (Nat × String) :=
  [(29900, "        _4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"),
   (29609, "        _5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];"),
   (29446, "        _4 = Box::<[Interval; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"),
   (30623, "        _28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];")]

def checked (image : List String) : Bool :=
  rows.all fun (line, row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  returns : NativeDotReturn14.Image raw manifest
  bound : checked (returns.calls.raw.capture.image.splitOn "\n") = true

def check (returns : NativeDotReturn14.Image raw manifest) : Option (Image raw manifest) :=
  if h : checked (returns.calls.raw.capture.image.splitOn "\n") = true then
    some ⟨returns,h⟩
  else none

theorem Image.lines (im : Image raw manifest) :
    ∀ row : Nat × String, ∀ (_member : row ∈ rows),
      (im.returns.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row member
  exact eq_of_beq (List.all_eq_true.mp im.bound row member)

theorem copy_succeeds {s : State} {kept : List Place} {mode : Alphabet} {limit index : Nat}
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (room : Space limit index (NativeDotDomain14.capacity mode)) :
    ∃ scratch source, NativeAlphabetCost14.copy s mode index = some (scratch, source) ∧
      NativeAlphabetCost14.measure scratch source = some (NativeDotDomain14.capacity mode) ∧
      Valid scratch.bytes scratch.owners (source :: kept) ∧
      Fence scratch.bytes scratch.owners (source :: kept) (copyRequest s mode index).endpoint := by
  let items := NativeConstants14.raw (.alphabet mode)
  obtain ⟨place, bytes, owners, checked, _, _, heap, loaded, advanced⟩ :=
    NativeSuffix14.allocate items valid fence room
  have assigned := (NativeHeapGuard14.checked_allocatePublish_spec checked).2
  unfold NativeHeapGuard14.allocatePublish at assigned
  obtain ⟨⟨p, m⟩, allocated, built⟩ := Option.bind_eq_some_iff.mp assigned
  obtain ⟨out, published, same⟩ := Option.bind_eq_some_iff.mp built
  cases same
  have src : NativeDomainOwners14.reserve s (layout mode index).scratch =
      some (place, ⟨s.bytes, owners⟩) := by
    have ready := NativeSuffix14.ready fence room (Nat.le_refl _)
    have allowed : VecPayload14.vacant s.bytes (header index) 3 = true ∧
        VecPayload14.vacant s.bytes (data index) (NativeDotDomain14.capacity mode) = true :=
      ⟨ready.2.2.2.2.2.1, ready.2.2.2.2.2.2⟩
    change (do
      if !(VecPayload14.vacant s.bytes (header index) 3 &&
          VecPayload14.vacant s.bytes (data index) items.length) then none else pure ()
      let (p,m) ← NativeLoan14.allocate s.owners (header index)
        (NativeHeapGuard14.fresh s.owners (data index) items.length)
      return (p, (⟨s.bytes,m⟩ : State))) = _
    have vacant : VecPayload14.vacant s.bytes (data index) items.length = true := allowed.2
    simp [allowed.1, vacant, allocated]
  refine ⟨⟨bytes,owners⟩,place,?_,?_,heap,advanced⟩
  · simp only [NativeAlphabetCost14.copy, src, NativeConstants14.initialized_exact, Bind.bind, Option.bind_some]
    change ((NativeSet14.publish s.bytes (NativeHeapGuard14.fresh s.owners (data index) items.length)
      (NativeNormalize14.view place) items).bind fun payload => some ((⟨payload,owners⟩ : State),place)) = _
    rw [published]
    rfl
  · unfold NativeAlphabetCost14.measure
    change ((NativeNormalize14.read bytes owners place).bind fun words =>
      some (MirNormalizationEntry14.sorted words).length) = _
    simp [loaded, MirNormalizationEntry14.sorted, items, NativeDotDomain14.capacity]


/-- At second-allocation refusal, only the first span must fit. Its
initialized words and registered reservation survive in the checkpoint. -/
theorem reserve_refusal {s : State} {kept : List Place} {mode : Alphabet} {limit funds : Nat}
    (newline : Bool) (valid : Valid s.bytes s.owners kept)
    (fence : Fence s.bytes s.owners kept limit)
    (room : Space limit (nextIndex limit) (NativeDotDomain14.capacity mode))
    (first : 8 * NativeDotDomain14.capacity mode ≤ funds)
    (short : funds < domainCost mode) :
    ∃ scratch source, Valid scratch.bytes scratch.owners (source :: kept) ∧
      Fence scratch.bytes scratch.owners (source :: kept) (copyRequest s mode (nextIndex limit)).endpoint ∧
      run s kept limit mode newline funds =
        ⟨[copyRequest s mode (nextIndex limit)], funds - 8 * NativeDotDomain14.capacity mode,
          .error (.denied (.copied scratch source)
            (domainRequest scratch mode (nextIndex limit) (NativeDotDomain14.capacity mode)))⟩ := by
  obtain ⟨scratch, source, copied, measured, heap, advanced⟩ := copy_succeeds valid fence room
  have low : funds - 8 * NativeDotDomain14.capacity mode < 8 * NativeDotDomain14.capacity mode := by
    unfold domainCost at short
    omega
  exact ⟨scratch, source, heap, advanced, run_reserve_denied copied measured first low⟩

theorem typed_value {out : Returned} {mode : Alphabet} {newline : Bool} {typed : MirDot14.Receipt}
    {box : MirBox14.Layout} {owner : Nat} {address : MirBox14.Usize}
    (admitted : MirBox14.admissible box (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true)
    (typedRun : MirDot14.run box owner address mode newline = some typed)
    (nativeValue : out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode newline)) :
    out.state.read out.result = some (typed.value.map MirNormalization14.project) := by
  have same := MirDot14.exact_value box owner address mode newline admitted
  rw [typedRun] at same
  exact nativeValue.trans same.symm


private theorem fold_same_slot {operands : List NativeDomain14.Slot}
    {start out : NativeGrow14.State} {words : List MirNormalization14.WordInterval}
    (empty : start.plan = []) (ran : NativeGrow14.fold operands start words = some out) :
    out.slot = start.slot := by
  induction words generalizing start with
  | nil => cases ran; rfl
  | cons x xs ih =>
    obtain ⟨next, pushed, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨loaded, read⟩ := NativeGrow14.push_loaded pushed
    cases NativeGrow14.push_cases read pushed with
    | spare =>
      have kept := ih (by exact empty) tail
      exact kept
    | grow a rest guard full bank => simp [empty] at bank

theorem growth_placement {before : State} {kept : List Place} {mode : Alphabet} {index : Nat}
    {p : Prepared} (plan : NativeDotPlan14.Admitted before kept mode index p)
    {out : Returned} (effect : NativeDotReturn14.Effect p 32 out) :
    out.result = ⟨(growthRequest p ⟨data index, 4⟩).header,
      (growthRequest p ⟨data index, 4⟩).owner, (growthRequest p ⟨data index, 4⟩).epoch⟩ ∧
    NativeNormalize14.registered out.state.owners out.result =
      some (NativeGrow14.moved p.growth.slot ⟨data index, 4⟩).region ∧
    (growthRequest p ⟨data index, 4⟩).endpoint ≤
      NativeGrowSuffix14.mark (data index) (NativeDotPlan14.upper mode) := by
  obtain ⟨x, xs, mid, final, emitted, pushed, _, noMore, tail⟩ := NativeDotPrice14.first plan
  have ran : NativeGrow14.fold p.operands p.growth p.emitted = some final := by
    rw [emitted]
    exact Option.bind_eq_some_iff.mpr ⟨mid, pushed, tail⟩
  obtain ⟨g, native, paid⟩ := NativeDotPrice14.paid plan (amount := 32) (Nat.le_refl _)
  have eq := Option.some.inj (native.symm.trans ran)
  subst g
  have midSlot : mid.slot = NativeGrow14.moved p.growth.slot ⟨data index, 4⟩ := by
    have capacity := plan.capacity
    have bank := NativeDotPrice14.bank plan
    cases NativeGrow14.push_cases plan.ready.empty pushed with
    | spare _ room => simp [capacity] at room
    | grow a rest _ _ response =>
      have same := (List.cons.inj (bank.symm.trans response)).1
      rw [same]
  have slot := (fold_same_slot noMore tail).trans midSlot
  have result := effect.result
  rw [paid, NativeDotReturn14.resultPlace, slot] at result
  have reg := effect.region
  rw [paid] at reg
  change NativeNormalize14.registered out.state.owners out.result = some final.slot.region at reg
  rw [slot] at reg
  have inside : (⟨data index, 4⟩ : NativeGrow14.Allocation) ∈
      NativeGrowSuffix14.plan (data index) (NativeDotPlan14.upper mode) 0 := by
    rw [← plan.bank, NativeDotPrice14.bank plan]
    exact List.mem_cons_self
  exact ⟨result, reg, NativeGrowSuffix14.plan_bounds inside⟩


/-- Denial at the singleton is provable with only the domain address room.
The shared domain loan already exists at the refused allocation. -/
theorem singleton_refusal {s : State} {kept : List Place} {mode : Alphabet} {limit funds : Nat}
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : mark mode (nextIndex limit) ≤ 2^64)
    (domainPaid : domainCost mode ≤ funds) (short : funds - domainCost mode < 8) :
    ∃ made d scratch borrowed frame left,
      NativeDotDomain14.Receipt s kept mode (nextIndex limit) made d ∧
      NativeAlphabetHeld14.Borrowed made d (d :: kept) (mark mode (nextIndex limit)) left borrowed.owners ∧
      run s kept limit mode false funds =
        ⟨domainRequests s scratch mode (nextIndex limit), funds - domainCost mode,
          .error (.denied (.borrowed borrowed frame left)
            (newlineRequest borrowed (NativeDotCaller14.single limit mode)))⟩ := by
  obtain ⟨made, d, built, dom⟩ := NativeDotDomain14.succeeds valid fence
    (NativeSuffix14.nextIndex_above limit) (NativeSuffix14.nextIndex_positive limit) space
  obtain ⟨scratch, source, staged⟩ := NativeAlphabetCost14.staged built
  obtain ⟨left, owners, borrowed, live⟩ := NativeAlphabetHeld14.borrow_owned
    dom.owned dom.heap dom.fence (by simp)
  let state : State := ⟨made.bytes, owners⟩
  let frame := NativeFrame14.setCell (NativeEarlyDot14.start d) 7 (.initialized (.shared left))
  have issued : borrowLocalFrom made (NativeEarlyDot14.start d) 3 7 = some (state, frame, left) := by
    unfold borrowLocalFrom
    rw [show NativeDomainOwners14.ownedAt (NativeEarlyDot14.start d) 3 = some d from rfl]
    simp only [Bind.bind, Option.bind_some, borrowed]
    rfl
  have paid := domain_accepted (funds := funds) staged (by rwa [domain_cost])
  refine ⟨made, d, scratch, state, frame, left, dom, live, ?_⟩
  unfold run
  rw [NativePlacementPayMeter14.bind_accepted paid, domain_cost]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [NativePlacementPayMeter14.bind_stopped (singleton_denied issued short)]
  simp [NativePlacementPayMeter14.Receipt.prepend]


theorem singleton_placement {borrowed after : State} {d newline : Place} {index : Nat}
    (ran : NativeDomainOwners14.makeNewline borrowed (NativeDotOperands14.storage index) d =
      some (after, newline)) :
    newline = ⟨(newlineRequest borrowed index).header, (newlineRequest borrowed index).owner, 0⟩ ∧
    NativeNormalize14.registered after.owners newline =
      some ⟨(newlineRequest borrowed index).owner, 0, (newlineRequest borrowed index).data, 1, true⟩ ∧
    (newlineRequest borrowed index).endpoint = endAddress index 1 := by
  unfold NativeDomainOwners14.makeNewline at ran
  split at ran
  · rename_i admitted
    obtain ⟨⟨p, allocated⟩, reserve, ran⟩ := Option.bind_eq_some_iff.mp ran
    change (if _ then _ else _) = _ at ran
    split at ran
    · obtain ⟨bytes, _, equal⟩ := Option.bind_eq_some_iff.mp ran
      cases equal
      obtain ⟨_, wherePlaced, reg, _, _⟩ := NativeDomainOwners14.reserve_spec reserve
      exact ⟨wherePlaced, reg, rfl⟩
    · contradiction
  · contradiction

end RegexRel.SourceMatch.Trust.NativePlacementPay14
