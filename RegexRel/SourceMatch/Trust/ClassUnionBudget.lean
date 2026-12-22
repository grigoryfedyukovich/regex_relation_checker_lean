module

public import RegexRel.SourceMatch.Trust.ClassScannerStorage

/-! Bracket-local accounting for the interval storage live at the two union
calls. The previous allocation is carried to the next call, while the sum
uses its merged length. Positive shorthand constructors use an exact
output reservation. Negative shorthand results use the target push growth
rule. A successful range still owns two singleton endpoint buffers. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassUnionBudget

open ClassUnionStorage (Buffer merge ready pushCapacity)
open ClassAllocation (Request)
open ClassScannerStorage (Typed)
open ClassAllocationPrefix (Operand)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy ClassItem)
open ParserSites (Fault Result abortAt)
open RustCharsetPrimitives (u32Max)

structure Frame where
  request : Request
  before : Buffer
  operand : Buffer
  endpoints : Nat
  after : Buffer
  deriving DecidableEq, Repr

def Frame.liveBytes (f : Frame) : Nat :=
  f.before.bytes + f.operand.bytes + 8 * f.endpoints + f.after.bytes

def Frame.afterOldDrop (f : Frame) : Nat := f.liveBytes - f.before.bytes

/-- The previous backing block is dropped before the return value moves
into slot 9. Both counted operands still exist at that point. -/
theorem overlap_drop (f : Frame) :
    f.before.bytes + f.afterOldDrop = f.liveBytes ∧
      f.afterOldDrop = f.operand.bytes + 8 * f.endpoints + f.after.bytes := by
  simp [Frame.afterOldDrop,Frame.liveBytes]
  omega

/-- A budget on the returned vector alone can miss a two-buffer peak
even when the previous vector has merged most of its input rows. -/
theorem overlap_strict (f : Frame) (previous : 0 < f.before.capacity) :
    f.after.bytes < f.liveBytes := by
  simp [Frame.liveBytes, Buffer.bytes]
  omega

def operandCapacity (tok : ClassItem) (length : Nat) : Nat :=
  match tok with
  | .unit (.escaped c) =>
    if c = 'D' ∨ c = 'W' ∨ c = 'S' then pushCapacity length else length
  | _ => length

def endpointSlots : ClassItem → Nat
  | .range .. => 2
  | .unit _ => 0

def makeFrame (tok : ClassItem) (before : Buffer) (incoming : List Interval) : Frame :=
  let operand : Buffer := ⟨incoming,operandCapacity tok incoming.length⟩
  ⟨ClassAllocation.request tok before.rows incoming,before,operand,endpointSlots tok,merge before operand⟩

/-- Releases in a completed caller frame, annotated with the capacity of
the blocks owned at each drop. The return buffer moves between the old
accumulator drop and the operand drops. -/
def releases (f : Frame) : List (Nat × Nat) :=
  if f.request.classBlock = 65 then
    [(66,f.before.bytes),(67,f.operand.bytes),(68,8),(72,8)]
  else [(70,f.before.bytes),(72,f.operand.bytes)]

theorem release_sites (tok : ClassItem) (before : Buffer) (incoming : List Interval) (count : Nat) :
    (releases (makeFrame tok before incoming)).map Prod.fst =
      ((ClassCleanup.commit ClassCleanup.canonical tok count).getD []).filterMap
        (fun e => if e.action = .drop then some e.block else none) := by
  cases tok <;> rfl

def completedReleases (record : List Frame) : List (Nat × Nat) :=
  record.flatMap releases

theorem slot_layout (before : Buffer) (tok : ClassItem) (incoming : List Interval)
    (old : ready before.rows) (item : ready incoming) :
    let f := makeFrame tok before incoming
    f.request.slots = f.after.capacity ∧
      f.request.slots < 2^64 ∧ f.after.bytes < 2^63 ∧
      f.after.valid ∧ ready f.after.rows := by
  obtain ⟨_, sum, bytes⟩ := ClassUnionStorage.union_width old item
  refine ⟨rfl,sum,bytes,?_,ClassUnionStorage.union_ready old item⟩
  exact (ClassUnionStorage.merge_reservation before _ 0).1

/-- The append arm at a union iteration stays on the reserved backing
block under the same push rule used by publication. -/
theorem union_append_reuses (old incoming : Buffer) (processed : Nat)
    (visiting : processed < (merge old incoming).capacity) :
    let selected := (MatchRelA3Charset.pinnedUnion.select old.rows incoming.rows).take processed
    let live := (selected.foldl (MatchRelA3Charset.pinnedUnion.merge.push u32Max) []).length
    SourceRelation.Checked.NativeTarget.grow (merge old incoming).capacity (live + 1) 4 =
      (merge old incoming).capacity := by
  have spare := (ClassUnionStorage.merge_reservation old incoming processed).2.2 visiting
  exact ite_eq_left (Nat.succ_le_of_lt spare)

def prepare (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (before : Buffer) (item : Operand) : Except ShorthandRoute.CallFault Frame := do
  let (tok, incoming) ← ClassAllocationPrefix.lower im.base.base a policy item
  return makeFrame tok before incoming

theorem prepared_typed (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (before : Buffer) (item : Operand) (old : ready before.rows) (sound : Typed policy item) :
    ∃ f, prepare im a policy before item = .ok f ∧ f.before = before ∧
      f.request.slots = f.after.capacity ∧
      f.request.slots < 2^64 ∧ f.after.bytes < 2^63 ∧
      f.after.valid ∧ ready f.after.rows := by
  obtain ⟨incoming, lowered, fit⟩ := ClassScannerStorage.lower_typed im.base.base a policy item sound
  exact ⟨makeFrame item.1 before incoming, by simp [prepare, lowered, Bind.bind, Except.bind,
    Pure.pure, Except.pure], rfl, slot_layout before item.1 incoming old fit⟩

theorem prepare_projects (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (before : Buffer) (item : Operand) (f : Frame)
    (read : prepare im a policy before item = .ok f)
    (fit : f.request.slots < 2^64) (limit : Nat) :
    ClassAllocationPrefix.step im a policy limit before.rows item =
      if limit < f.request.slots then .error (.union (.limit f.request))
      else .ok (f.after.rows,f.request) := by
  unfold prepare at read
  cases lowered : ClassAllocationPrefix.lower im.base.base a policy item with
  | error fault => simp [lowered, Bind.bind, Except.bind] at read
  | ok entry =>
    obtain ⟨tok,incoming⟩ := entry
    simp only [lowered, Bind.bind, Except.bind, Pure.pure, Except.pure] at read
    cases read
    have small : ¬2^64 ≤ (ClassAllocation.request tok before.rows incoming).slots :=
      Nat.not_le.mpr fit
    rw [ClassAllocationPrefix.step_exact _ _ _ _ _ _ _ _ lowered, ite_eq_right small]
    rfl

inductive Refusal where
  | operand (fault : ShorthandRoute.CallFault)
  | layout (request : ClassAllocation.Request)
  | overlap (frame : Frame)

def step (im : ClassAllocation.Image mir) (a : Address) (policy : Policy) (budget : Nat)
    (before : Buffer) (item : Operand) : Except Refusal Frame := do
  let f ← (prepare im a policy before item).mapError .operand
  if 2^63 ≤ f.after.bytes then throw (.layout f.request)
  else if budget < f.liveBytes then throw (.overlap f)
  else return f

/-- Every scanner member reaches the overlap guard. Raw width and signed
layout refusals are impossible at this call on the typed prefix. -/
theorem step_typed (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (before : Buffer) (item : Operand)
    (old : ready before.rows) (sound : Typed policy item) :
    ∃ f, prepare im a policy before item = .ok f ∧ f.before = before ∧
      f.request.slots = f.after.capacity ∧ f.request.slots < 2^64 ∧ f.after.bytes < 2^63 ∧
      f.after.valid ∧ ready f.after.rows ∧
      step im a policy budget before item =
        if budget < f.liveBytes then .error (.overlap f) else .ok f := by
  obtain ⟨f, prepared, preserved, capacity, word, layout, valid, next⟩ :=
    prepared_typed im a policy before item old sound
  refine ⟨f,prepared,preserved,capacity,word,layout,valid,next,?_⟩
  simp only [step,prepared,Except.mapError,Bind.bind,Except.bind,ite_eq_right (Nat.not_le.mpr layout)]
  split <;> rfl

structure Meter where
  accepted : List Frame
  retained : Buffer
  result : Except Refusal Unit

def meter (acquire : Buffer → Operand → Except Refusal Frame) :
    Buffer → List Operand → Meter
  | before, [] => ⟨[],before,.ok ()⟩
  | before, item :: tail =>
    match acquire before item with
    | .error fault => ⟨[],before,.error fault⟩
    | .ok f =>
      let later := meter acquire f.after tail
      ⟨f :: later.accepted,later.retained,later.result⟩

theorem meter_append (acquire : Buffer → Operand → Except Refusal Frame)
    (initial : Buffer) (priorItems suffix : List Operand)
    (middle : Buffer) (seen : List Frame)
    (admitted : meter acquire initial priorItems = ⟨seen,middle,.ok ()⟩) :
    let later := meter acquire middle suffix
    meter acquire initial (priorItems ++ suffix) = ⟨seen ++ later.accepted,later.retained,later.result⟩ := by
  induction priorItems generalizing initial seen with
  | nil => cases admitted; rfl
  | cons item tail ih =>
    rw [meter] at admitted
    cases first : acquire initial item with
    | error fault => rw [first] at admitted; cases admitted
    | ok frame =>
      rw [first] at admitted
      dsimp only at admitted
      cases next : meter acquire frame.after tail with
      | mk trace kept result =>
        rw [next] at admitted
        cases admitted
        simp only [List.cons_append, meter, first, ih frame.after trace next]

/-- Refusal leaves the precise allocation owned at the failed union
attempt. The admitted prefix and refused operand reconstruct its position. -/
theorem meter_first (acquire : Buffer → Operand → Except Refusal Frame)
    (initial : Buffer) (items : List Operand) (seen : List Frame) (retained : Buffer) (fault : Refusal) :
    meter acquire initial items = ⟨seen,retained,.error fault⟩ ↔
      ∃ priorItems item suffix,
        items = priorItems ++ item :: suffix ∧
        meter acquire initial priorItems = ⟨seen,retained,.ok ()⟩ ∧
        acquire retained item = .error fault := by
  constructor
  · intro stopped
    induction items generalizing initial seen with
    | nil => cases stopped
    | cons item tail ih =>
      rw [meter] at stopped
      cases first : acquire initial item with
      | error denial =>
        rw [first] at stopped
        cases stopped
        exact ⟨[],item,tail,rfl,rfl,first⟩
      | ok frame =>
        rw [first] at stopped
        dsimp only at stopped
        cases rest : meter acquire frame.after tail with
        | mk trace kept result =>
          rw [rest] at stopped
          cases stopped
          obtain ⟨priorItems,miss,suffix,split,prior,failure⟩ := ih frame.after trace rest
          exact ⟨item :: priorItems,miss,suffix,congrArg (item :: ·) split,
            by simp only [meter,first,prior],failure⟩
  · rintro ⟨priorItems,item,suffix,rfl,admitted,refused⟩
    simp only [meter_append acquire initial priorItems (item :: suffix) retained seen admitted,
      meter,refused,List.append_nil]

theorem meter_invariant (im : ClassAllocation.Image mir) (a : Address) (policy : Policy) (budget : Nat)
    (items : List Operand) (initial : Buffer) (old : ready initial.rows) (valid : initial.valid)
    (typed : ∀ item ∈ items, Typed policy item) :
    let ran := meter (step im a policy budget) initial items
    ready ran.retained.rows ∧ ran.retained.valid ∧
      (∀ f ∈ ran.accepted, f.liveBytes ≤ budget ∧ f.after.valid ∧ f.after.bytes < 2^63) ∧
      (∀ refusal, ran.result = .error refusal →
        ∃ f, refusal = .overlap f ∧ f.before = ran.retained ∧ budget < f.liveBytes) := by
  induction items generalizing initial with
  | nil => simp [meter,old,valid]
  | cons item items ih =>
    obtain ⟨f,_,preserved,_,_,wide,validAfter,readyAfter,stepped⟩ :=
      step_typed im a policy budget initial item old (typed item List.mem_cons_self)
    have nextTyped : ∀ entry ∈ items, Typed policy entry :=
      fun entry inTail => typed entry (List.mem_cons_of_mem _ inTail)
    simp only [meter, stepped]
    by_cases blocked : budget < f.liveBytes
    · simp [blocked,old,valid,preserved]
    · simp only [blocked,ite_false]
      obtain ⟨leftReady,leftValid,every,refused⟩ := ih f.after readyAfter validAfter nextTyped
      refine ⟨leftReady,leftValid,?_,refused⟩
      intro actual member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨Nat.le_of_not_gt blocked,validAfter,wide⟩
      · exact every actual tail

theorem retained_last (acquire : Buffer → Operand → Except Refusal Frame)
    (initial : Buffer) (items : List Operand) :
    let ran := meter acquire initial items
    ran.retained = ((ran.accepted.getLast?).map Frame.after).getD initial := by
  induction items generalizing initial with
  | nil => rfl
  | cons item items ih =>
    rw [meter]
    cases acquire initial item with
    | error => rfl
    | ok frame =>
      simp only [List.getLast?_cons,Option.map_some,Option.getD_some]
      rw [ih frame.after]
      cases (meter acquire frame.after items).accepted.getLast? <;> rfl

theorem meter_success_projects (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (items : List Operand) (initial final : Buffer) (accepted : List Frame)
    (old : ready initial.rows) (typed : ∀ item ∈ items, Typed policy item)
    (done : meter (step im a policy budget) initial items = ⟨accepted,final,.ok ()⟩) :
    ClassAllocationPrefix.meter (ClassAllocationPrefix.step im a policy (2^64 - 1)) initial.rows items =
      ⟨accepted.map Frame.request,.ok final.rows⟩ := by
  induction items generalizing initial accepted with
  | nil => cases done; rfl
  | cons item items ih =>
    obtain ⟨f,prepared,_,_,fits,_,_,next,stepped⟩ :=
      step_typed im a policy budget initial item old (typed item List.mem_cons_self)
    rw [meter,stepped] at done
    by_cases denied : budget < f.liveBytes
    · simp [denied] at done
    · simp only [denied,ite_false] at done
      cases onward : meter (step im a policy budget) f.after items with
      | mk trace kept result =>
        rw [onward] at done
        cases done
        have room : ¬ (2^64 - 1) < f.request.slots := by omega
        simp only [ClassAllocationPrefix.meter,prepare_projects im a policy initial item f prepared fits,
          ite_eq_right room, List.map_cons, ih f.after trace next
            (fun entry present => typed entry (List.mem_cons_of_mem _ present)) onward]

structure Checked where
  meter : Meter
  output : Except Refusal (Result (List Interval × Nat))
  cleanup : List RecursiveCleanup.Event

def run (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) : Checked :=
  let img := im.base.base
  let bracket := ClassAllocationPrefix.entries im.base.program img.norm.classes.sh.esc policy s i
  let path := meter (step im a policy budget) Buffer.empty bracket.scan.members
  ⟨path, do
    let () ← path.result
    return do
      let stop ← bracket.scan.ending
      match CharsetMatch.publish img.ops.program img.norm.program img.norm.classes.program
        img.norm.classes.sh.program policy.alphabet bracket.inverted path.retained.rows with
      | some (.ok ranges) => .ok (ranges,stop)
      | _ => .error (abortAt s.state.input i),
   if path.result.isOk then bracket.scan.events else []⟩

/-- A grammar fault survives the overlap budget exactly when every
preceding union does. The original scanner payload and cleanup survive
the admitted path, and an earlier union refusal suppresses both. -/
theorem run_fault_order (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) (fault : Fault)
    (ended : (ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc
      policy s i).scan.ending = .error fault) :
    let ran := run im a policy budget s i
    (ran.output = .ok (.error fault) ↔ ran.meter.result = .ok ()) ∧
      (ran.meter.result = .ok () → ran.cleanup =
        (ClassCleanup.entries im.base.program im.base.base.norm.classes.sh.esc policy s i).events) ∧
      (∀ refusal, ran.meter.result = .error refusal →
        ran.output = .error refusal ∧ ran.cleanup = []) := by
  have projected := ClassAllocationPrefix.entries_projects
    im.base.program im.base.base.norm.classes.sh.esc policy s i
  rw [projected]
  simp only [run,ended]
  generalize meter (step im a policy budget) Buffer.empty
    (ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members = measured
  cases measured with
  | mk accepted retained result =>
    cases result with
    | error refused => simp [Bind.bind,Except.bind,Except.isOk,Except.toBool]
    | ok accepted => cases accepted; simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.isOk,Except.toBool]

theorem run_invariant (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat) :
    let ran := (run im a policy budget s i).meter
    ready ran.retained.rows ∧ ran.retained.valid ∧
      (∀ f ∈ ran.accepted, f.liveBytes ≤ budget ∧ f.after.valid ∧ f.after.bytes < 2^63) ∧
      (∀ refusal, ran.result = .error refusal →
        ∃ f, refusal = .overlap f ∧ f.before = ran.retained ∧ budget < f.liveBytes) := by
  exact meter_invariant im a policy budget _ _ ClassUnionStorage.ready_empty (Nat.le_refl _)
    (ClassScannerStorage.entries_typed _ _ _ _ _)

theorem run_success_projects (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i : Nat)
    (admitted : (run im a policy budget s i).meter.result = .ok ()) :
    let ran := run im a policy budget s i
    let old := ClassAllocationPrefix.run im a policy (2^64 - 1) s i
    ∃ result, ran.output = .ok result ∧ old.output = .ok result ∧
      ran.meter.accepted.map Frame.request = old.accepted := by
  let bracket := ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i
  let acquired := meter (step im a policy budget) Buffer.empty bracket.scan.members
  change acquired.result = .ok () at admitted
  cases measured : acquired with
  | mk frames retained result =>
    rw [measured] at admitted
    cases admitted
    have projections := meter_success_projects im a policy budget bracket.scan.members Buffer.empty
      retained frames ClassUnionStorage.ready_empty
      (ClassScannerStorage.entries_typed _ _ _ _ _) measured
    change ClassAllocationPrefix.meter (ClassAllocationPrefix.step im a policy (2^64 - 1)) []
      bracket.scan.members = ⟨frames.map Frame.request,.ok retained.rows⟩ at projections
    unfold run ClassAllocationPrefix.run
    have selected : meter (step im a policy budget) Buffer.empty bracket.scan.members =
        ⟨frames,retained,.ok ()⟩ := measured
    simp only [show ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc
      policy s i = bracket from rfl, selected, projections,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact ⟨_,rfl,rfl,True.intro⟩

/-- The bracket hands its actual final interval rows to a typed AST label.
Normalization and scalar membership are inherited from the selected
publication body after the raw reservations. -/
theorem run_published (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (budget : Nat) (s : ClassRoute.Ready) (i stop : Nat) (rows : List Interval)
    (returned : (run im a policy budget s i).output = .ok (.ok (rows,stop))) :
    let bracket := ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i
    let ran := (run im a policy budget s i).meter
    ready rows ∧
      (∀ letter, RustIntervals.test rows letter =
        (policy.alphabet.admits letter &&
          (if bracket.inverted then !RustIntervals.test ran.retained.rows letter
            else RustIntervals.test ran.retained.rows letter))) := by
  let base := im.base.base
  let bracket := ClassAllocationPrefix.entries im.base.program base.norm.classes.sh.esc policy s i
  let measured := (run im a policy budget s i).meter
  obtain ⟨shape,_⟩ := run_invariant im a policy budget s i
  obtain ⟨actual, publication, bounds, normal, member, _⟩ := CharsetMatch.published_membership
    base.ops base.norm policy.alphabet bracket.inverted measured.retained.rows shape.1 shape.2
  change (do
    let () ← measured.result
    return (do
      let close ← bracket.scan.ending
      match CharsetMatch.publish base.ops.program base.norm.program base.norm.classes.program
        base.norm.classes.sh.program policy.alphabet bracket.inverted measured.retained.rows with
      | some (.ok ranges) => .ok (ranges,close)
      | _ => .error (abortAt s.state.input i))) = _ at returned
  rw [publication] at returned
  cases meterStatus : measured.result with
  | error refusal =>
    rw [meterStatus] at returned
    cases returned
  | ok completed =>
    cases completed
    rw [meterStatus] at returned
    cases scannerStatus : bracket.scan.ending with
    | error fault =>
      rw [scannerStatus] at returned
      cases returned
    | ok close =>
      rw [scannerStatus] at returned
      have same := congrArg Prod.fst (Except.ok.inj (Except.ok.inj returned))
      change actual = rows at same
      exact ⟨same ▸ ⟨bounds,normal⟩,same ▸ member⟩

end RegexRel.SourceMatch.Trust.ClassUnionBudget
