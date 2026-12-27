module

public import RegexRel.SourceMatch.Trust.NativeDotState14
public import RegexRel.SourceMatch.Trust.NativePaidGrowth14
public import RegexRel.SourceMatch.Trust.NativeSubtract14

/-! The growing subtraction at dot's false-arm call. Resolve the two
live arguments in the caller's registry before reserving the empty
result on that same heap. The paid fold performs the native pushes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotGrowth14

open NativeDomainOwners14 (State Storage DomainStorage localFrame dotSite)
open NativeDotState14 (arguments pointer)
open NativeFrame14 (Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place Pointer)
open NativeNormalize14 (Memory view registered)
open NativeDomain14 (Slot fetch)
open NativeHeapGuard14 (Fits checkedAllocatePublish)
open NativeTransfer14 (receiver)
open MirNormalization14 (WordInterval project)

structure Prepared where
  leftLoan : Pointer
  rightLoan : Pointer
  left : Slot
  right : Slot
  leftWords : List WordInterval
  rightWords : List WordInterval
  result : Place
  memory : Memory
  frame : Stack Value
  growth : NativeGrow14.State

def Prepared.emitted (p : Prepared) : List WordInterval :=
  NativeSubtract14.subtractWords p.leftWords p.rightWords

def Prepared.operands (p : Prepared) : List Slot := [p.left, p.right]

def Prepared.pay (p : Prepared) (funds : Nat) : NativePaidGrowth14.Result :=
  NativePaidGrowth14.fold p.operands p.growth funds p.emitted

def prepare (ready : State) (args : Stack Value) (kept : List Place) (header : Nat)
    (plan : List NativeGrow14.Allocation) : Option Prepared := do
  let ([.shared l, .shared r], frame) ←
    NativeFrame14.collect 10 localFrame NativeSetCall14.copyable args [.move 7,.copy 8] | none
  let a ← receiver ready.owners l
  let b ← receiver ready.owners r
  let xs ← fetch ready.bytes a
  let ys ← fetch ready.bytes b
  let (p,bytes,m) ← checkedAllocatePublish ready.bytes ready.owners
    (l.place :: r.place :: kept) header 4 0 []
  let d : Slot := ⟨NativeHeapGuard14.fresh ready.owners 4 0,view p⟩
  if NativeDomain14.apart a b then
    return ⟨l,r,a,b,xs,ys,p,m,frame,⟨bytes,d,plan⟩⟩
  else none

def enter (s : State) (layout : DomainStorage) (single : Storage) (mode : Alphabet)
    (kept : List Place) (header : Nat) (plan : List NativeGrow14.Allocation) : Option Prepared := do
  let (ready,args,_,_) ← arguments s layout single mode
  prepare ready args kept header plan

def run (s : State) (layout : DomainStorage) (single : Storage) (mode : Alphabet)
    (kept : List Place) (header : Nat) (plan : List NativeGrow14.Allocation)
    (funds : Nat) : Option (Prepared × NativePaidGrowth14.Result) := do
  let p ← enter s layout single mode kept header plan
  return (p,p.pay funds)

theorem call_row (image : NativeSetCall14.Input raw manifest) :
    (image.raw.capture.image.splitOn "\n")[29918-1]? = some dotSite.render :=
  (image.site (show dotSite ∈ NativeSetCall14.sites by decide)).2.2

private theorem receiver_exact {m : Memory} {ptr : Pointer} {r : NativeSet14.Region}
    (live : NativeFrameGuard14.LiveShared m ptr)
    (reg : registered m ptr.place = some r) :
    receiver m ptr = some ⟨r, view ptr.place⟩ := by
  obtain ⟨a, loan, found, id, _, _⟩ := live.locate
  have payload : a.payload = some r := by
    simpa [registered,NativeLoan14.locate,found,id] using reg
  simp [receiver,live.1,NativeLoan14.read,loan,payload]

private theorem grow_apart {bytes p q r t xs ys}
    (sep : NativeNormalize14.separate p q r t)
    (left : NativeSet14.read bytes r (view p) = some xs)
    (right : NativeSet14.read bytes t (view q) = some ys) :
    NativeDomain14.apart ⟨r,view p⟩ ⟨t,view q⟩ := by
  have l : r.owner = p.id := (NativeSet14.read_spec left).1.2.1
  have rr : t.owner = q.id := (NativeSet14.read_spec right).1.2.1
  exact ⟨by rw [l,rr]; exact sep.1, sep.2⟩

private theorem operand_distinct {ready : State} {l r : Pointer} {mode : Alphabet}
    (left : NativeFrameGuard14.LiveShared ready.owners l)
    (right : NativeFrameGuard14.LiveShared ready.owners r)
    (lval : (NativeSharedState14.readShared ready.bytes ready.owners l).map (List.map project) =
      some (RustCharsetPrimitives.alphabetIntervals mode))
    (rval : (NativeSharedState14.readShared ready.bytes ready.owners r).map (List.map project) =
      some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline)) :
    l.place ≠ r.place := by
  intro eq
  rw [NativeSharedState14.readShared_eq left,eq,← NativeSharedState14.readShared_eq right,rval] at lval
  have same := Option.some.inj lval
  cases mode <;> exact (by decide : _ ≠ _) same

private theorem active_frame {m after : Memory} {ptr : Pointer}
    (active : NativeFrameGuard14.LiveShared m ptr)
    (same : after.atAddress ptr.place.address = m.atAddress ptr.place.address) :
    NativeFrameGuard14.LiveShared after ptr := by
  simpa only [NativeFrameGuard14.LiveShared,NativeLoan14.read,NativeLoan14.locateLoan,
    NativeLoan14.locate,same] using active

structure Ready (before : State) (kept : List Place) (mode : Alphabet) (p : Prepared) : Prop where
  leftActive : NativeFrameGuard14.LiveShared p.memory p.leftLoan
  rightActive : NativeFrameGuard14.LiveShared p.memory p.rightLoan
  leftResolved : receiver p.memory p.leftLoan = some p.left
  rightResolved : receiver p.memory p.rightLoan = some p.right
  leftRead : fetch p.growth.bytes p.left = some p.leftWords
  rightRead : fetch p.growth.bytes p.right = some p.rightWords
  leftValue : p.leftWords.map project = RustCharsetPrimitives.alphabetIntervals mode
  rightValue : p.rightWords.map project = RustCharsetPrimitives.singleton RustCharsetAlphabet.newline
  empty : fetch p.growth.bytes p.growth.slot = some []
  separated : NativeSubtract14.Separated p.left p.right p.growth.slot
  heap : NativeHeapGuard14.Valid p.growth.bytes p.memory
    (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept)
  outputLocation : p.growth.slot.place = view p.result
  outputRegion : registered p.memory p.result = some p.growth.slot.region
  callerBytes : ∀ q, ¬ NativeNormalize14.footprint p.result p.growth.slot.region q →
    p.growth.bytes q = before.bytes q

private theorem allocation_frame {before : State} {ps header p bytes after}
    (ran : checkedAllocatePublish before.bytes before.owners ps header 4 0 [] =
      some (p,bytes,after)) {q : Nat} (old : before.owners.atAddress q ≠ none) :
    after.atAddress q = before.owners.atAddress q := by
  obtain ⟨_, ran⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at ran
  obtain ⟨⟨a,m⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  obtain ⟨vacant,_,_,_,elsewhere⟩ := NativeLoan14.allocate_spec alloc
  exact elsewhere q (fun equal => old (equal ▸ vacant))

theorem prepare_exact {s layout single mode ready args l r}
    (initial : NativeRegistry14.Valid s.owners)
    (entered : arguments s layout single mode = some (ready,args,l,r))
    {kept header plan result bytes memory}
    (tracked : NativeHeapGuard14.Valid ready.bytes ready.owners (l.place :: r.place :: kept))
    (allocated : checkedAllocatePublish ready.bytes ready.owners
      (l.place :: r.place :: kept) header 4 0 [] = some (result,bytes,memory)) :
    ∃ p, enter s layout single mode kept header plan = some p ∧ Ready ready kept mode p ∧
      p.leftLoan = l ∧ p.rightLoan = r ∧ p.result = result ∧ p.memory = memory ∧
      p.growth.bytes = bytes ∧ p.growth.plan = plan ∧
      p.frame 7 = .moved ∧ p.frame 8 = .initialized (.shared r) ∧ p.frame 9 = args 9 := by
  obtain ⟨_,_,_,leftVal,rightVal⟩ := NativeDotState14.arguments_valid initial entered
  obtain ⟨frame,collected,_,moved,copied,keep9,leftLive,rightLive⟩ :=
    NativeDotState14.collect_arguments initial entered
  obtain ⟨lr,xs,lreg,lread⟩ := tracked.live l.place (by simp)
  obtain ⟨rr,ys,rreg,rread⟩ := tracked.live r.place (by simp)
  let a : Slot := ⟨lr,view l.place⟩
  let b : Slot := ⟨rr,view r.place⟩
  let d : Slot := ⟨NativeHeapGuard14.fresh ready.owners 4 0,view result⟩
  have lload : fetch ready.bytes a = some xs := lread
  have rload : fetch ready.bytes b = some ys := rread
  have ab := grow_apart
    (tracked.separated l.place (by simp) r.place (by simp)
      (operand_distinct leftLive rightLive leftVal rightVal) lr rr lreg rreg) lread rread
  have checkA : receiver ready.owners l = some a := receiver_exact leftLive lreg
  have checkB : receiver ready.owners r = some b := receiver_exact rightLive rreg
  have leftValue : xs.map project = RustCharsetPrimitives.alphabetIntervals mode := by
    rw [NativeSharedState14.readShared_eq leftLive] at leftVal
    simpa [NativeNormalize14.read,lreg,lread] using leftVal
  have rightValue : ys.map project = RustCharsetPrimitives.singleton RustCharsetAlphabet.newline := by
    rw [NativeSharedState14.readShared_eq rightLive] at rightVal
    simpa [NativeNormalize14.read,rreg,rread] using rightVal
  obtain ⟨heap,loc,load,survive,bytesFrame⟩ := NativeHeapGuard14.checked_extend tracked allocated
  have outputRegion : registered memory result = some d.region := by
    simp [registered,loc,d]
  have empty : fetch bytes d = some [] := by
    simpa [NativeNormalize14.read,outputRegion,d,fetch] using load
  have leftReg := (survive l.place (by simp)).1.trans lreg
  have rightReg := (survive r.place (by simp)).1.trans rreg
  have leftRead : fetch bytes a = some xs := by
    have same := (survive l.place (by simp)).2
    simpa [NativeNormalize14.read,leftReg,lreg,lread,fetch,a] using same
  have rightRead : fetch bytes b = some ys := by
    have same := (survive r.place (by simp)).2
    simpa [NativeNormalize14.read,rightReg,rreg,rread,fetch,b] using same
  have different (ptr : Pointer) (live : NativeFrameGuard14.LiveShared ready.owners ptr) :
      ptr.place ≠ result := by
    obtain ⟨_,_,found,_,_,_⟩ := live.locate
    obtain ⟨_,raw⟩ := NativeHeapGuard14.checked_allocatePublish_spec allocated
    unfold NativeHeapGuard14.allocatePublish at raw
    obtain ⟨⟨q,m⟩,allocation,raw⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp raw
    cases eq
    obtain ⟨vacant, placeEq, _⟩ := NativeLoan14.allocate_spec allocation
    intro identical
    rw [identical,placeEq,vacant] at found
    contradiction
  have bridge (ptr : Pointer) (live : NativeFrameGuard14.LiveShared ready.owners ptr) :
      NativeFrameGuard14.LiveShared memory ptr := by
    obtain ⟨_,_,found,_,_,_⟩ := live.locate
    exact active_frame live (allocation_frame allocated (by simp [found]))
  have ad := grow_apart (heap.separated l.place (by simp) result (by simp)
    (different l leftLive) lr d.region leftReg outputRegion) leftRead empty
  have bd := grow_apart (heap.separated r.place (by simp) result (by simp)
    (different r rightLive) rr d.region rightReg outputRegion) rightRead empty
  let p : Prepared := ⟨l,r,a,b,xs,ys,result,memory,frame,⟨bytes,d,plan⟩⟩
  refine ⟨p,?_,⟨bridge l leftLive,bridge r rightLive,
    receiver_exact (bridge l leftLive) leftReg,receiver_exact (bridge r rightLive) rightReg,
    leftRead,rightRead,leftValue,rightValue,empty,
    ⟨ab,ad,bd⟩,heap,rfl,outputRegion,bytesFrame⟩,rfl,rfl,rfl,rfl,rfl,rfl,moved,copied,keep9⟩
  simp [enter,entered,prepare,collected,checkA,checkB,lload,rload,allocated,
    show NativeDomain14.apart a b from ab,p,d]

theorem complete {before kept mode p funds} (ready : Ready before kept mode p)
    (ok : (p.pay funds).stop = none) :
    NativeSubtract14.subtract p.left p.right p.growth = some (p.pay funds).state ∧
      NativeSubtract14.Receipt p.left p.right p.growth (p.pay funds).state p.leftWords p.rightWords := by
  have native : NativeGrow14.fold p.operands p.growth p.emitted = some (p.pay funds).state :=
    NativePaidGrowth14.fold_success ok
  have ran := (NativeSubtract14.subtract_agrees_fold ready.leftRead ready.rightRead ready.empty
    ready.separated).trans native
  exact ⟨ran, NativeSubtract14.subtract_exact ready.leftRead ready.rightRead ready.empty ready.separated ran⟩

private theorem read_resolved {m : Memory} {ptr : Pointer} {a : Slot} {bytes xs}
    (resolved : receiver m ptr = some a) (decoded : fetch bytes a = some xs) :
    NativeSharedState14.readShared bytes m ptr = some xs := by
  unfold receiver at resolved
  split at resolved
  · rename_i shared
    obtain ⟨r, got, eq⟩ := Option.bind_eq_some_iff.mp resolved
    cases eq
    simp [NativeSharedState14.readShared,shared,got]
    exact decoded
  · contradiction

/-- Both caller loans remain readable on the grown heap. The decoded
destination agrees with the captured subtraction and the false dot arm. -/
theorem complete_pinned (image : NativeSetCall14.Input raw manifest)
    {before kept mode p funds} (ready : Ready before kept mode p)
    (ok : (p.pay funds).stop = none) :
    (image.raw.capture.image.splitOn "\n")[29918-1]? = some dotSite.render ∧
    NativeSharedState14.readShared (p.pay funds).state.bytes p.memory p.leftLoan = some p.leftWords ∧
    NativeSharedState14.readShared (p.pay funds).state.bytes p.memory p.rightLoan = some p.rightWords ∧
    NativeDomain14.values (p.pay funds).state.bytes (p.pay funds).state.slot =
      some (RustCharsetAlphabet.dotIntervals mode false) ∧
    image.image.program.subtract.val.run (RustCharsetPrimitives.alphabetIntervals mode)
      (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) =
      .ok (RustCharsetAlphabet.dotIntervals mode false) := by
  obtain ⟨_,receipt⟩ := complete ready ok
  have dot : NativeSubtract14.expected p.leftWords p.rightWords =
      RustCharsetAlphabet.dotIntervals mode false := by
    rw [NativeSubtract14.expected,ready.leftValue,ready.rightValue]
    rfl
  refine ⟨call_row image, read_resolved ready.leftResolved receipt.left,
    read_resolved ready.rightResolved receipt.right, dot ▸ receipt.projected, ?_⟩
  rw [← ready.leftValue, ← ready.rightValue, ← dot,
    CharsetAdmission12.Program.subtract_exact, MatchRelA3Charset.pinned_subtract_exact]

theorem caller_frame {before kept mode p funds} (ready : Ready before kept mode p)
    (ok : (p.pay funds).stop = none) {q : Nat}
    (head : NativeGrow14.Outside p.growth.slot.place.header 24 q)
    (data : NativeGrow14.Outside p.growth.slot.region.data (8*p.growth.slot.region.capacity) q)
    (pool : ∀ a ∈ p.growth.plan, NativeGrow14.Outside a.data (8*a.capacity) q) :
    (p.pay funds).state.bytes q = before.bytes q := by
  obtain ⟨computed,_⟩ := complete ready ok
  refine (NativeSubtract14.subtract_frame computed q head data pool).trans (ready.callerBytes q ?_)
  rw [ready.outputLocation] at head
  change q < p.result.address ∨ p.result.address + 24 ≤ q at head
  unfold NativeNormalize14.footprint NativeGrow14.Outside at *
  omega

theorem denied {p : Prepared} {funds cost}
    (short : (p.pay funds).stop = some (.denied cost)) :
    ∃ x loaded a rest, p.emitted[(p.pay funds).accepted]? = some x ∧
      fetch (p.pay funds).state.bytes (p.pay funds).state.slot = some loaded ∧
      loaded.length = (p.pay funds).state.slot.region.capacity ∧
      (p.pay funds).state.plan = a :: rest ∧ cost = NativePaidGrowth14.allocationBytes a ∧
      (p.pay funds).remaining < cost :=
  NativePaidGrowth14.fold_denied short

end RegexRel.SourceMatch.Trust.NativeDotGrowth14
