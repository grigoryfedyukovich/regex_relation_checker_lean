module

public import RegexRel.SourceMatch.Trust.NativeDotGrowth14
public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeHistory14

/-! The successful growing subtraction returns its new Vec epoch in the
reserved header. The dot caller then releases the operand references,
drops the two owned temporaries and returns the moved subtraction result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotReturn14

open NativeDotGrowth14 (Prepared Ready)
open NativeDomainOwners14 (Returned localFrame ownLocal moveLocal)
open NativeLoan14 (Allocation Place Pointer locate locateLoan place store release free)
open NativeNormalize14 (Memory registered view clear)
open NativeFrame14 (setCell Cell)
open NativeHistory14 (Future Gone)

def rows : List (Nat × String) :=
  [(29921,"    bb6: {"),
   (29922,"        drop(_3) -> [return: bb7, unwind unreachable];"),
   (29925,"    bb7: {"),
   (29926,"        _3 = move _6;"),
   (29927,"        drop(_9) -> [return: bb8, unwind unreachable];"),
   (29930,"    bb8: {"),
   (29931,"        _0 = move _3;"),
   (29932,"        return;")]

def checked (image : List String) : Bool :=
  rows.all fun (line,row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  calls : NativeSetCall14.Input raw manifest
  bound : checked (calls.raw.capture.image.splitOn "\n") = true

def check (calls : NativeSetCall14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (calls.raw.capture.image.splitOn "\n") then some ⟨calls,h⟩ else none

theorem Image.lines (im : Image raw manifest) :
    ∀ row, ∀ (_mem : row ∈ rows),
      (im.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.bound row mem)

def resultPlace (p : Prepared) (g : NativeGrow14.State) : Place :=
  {p.result with epoch := g.slot.region.epoch}

def publish (p : Prepared) (g : NativeGrow14.State) : Option Memory := do
  let a ← locate p.memory p.result.address p.result
  let q := resultPlace p g
  if a.stack = [] ∧ view q = g.slot.place ∧ p.result.epoch ≤ q.epoch then
    return store p.memory p.result.address
      (some {a with epoch := q.epoch, payload := some g.slot.region})
  else none

structure Published (p : Prepared) (g : NativeGrow14.State) (m : Memory) : Prop where
  registry : NativeRegistry14.Valid m
  registration : registered m (resultPlace p g) = some g.slot.region
  location : view (resultPlace p g) = g.slot.place
  future : Future p.memory m
  nextId : m.nextId = p.memory.nextId
  frame : NativeLoan14.PreservesElsewhere p.memory m p.result.address

private theorem push_epoch {operands s x out}
    (ran : NativeGrow14.push operands s x = some out) :
    s.slot.region.epoch ≤ out.slot.region.epoch := by
  obtain ⟨xs,rd⟩ := NativeGrow14.push_loaded ran
  cases NativeGrow14.push_cases rd ran with
  | spare => exact Nat.le_refl _
  | grow => exact Nat.le_succ _

theorem fold_epoch {operands s xs out}
    (ran : NativeGrow14.fold operands s xs = some out) :
    s.slot.region.epoch ≤ out.slot.region.epoch := by
  induction xs generalizing s with
  | nil => cases ran; exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨_, pushed, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (push_epoch pushed).trans (ih rest)

theorem publish_paid {before kept mode p funds} (ready : Ready before kept mode p)
    (success : (p.pay funds).stop = none) (owned : NativeClassEntry14.Owned p.memory p.result) :
    ∃ m, publish p (p.pay funds).state = some m ∧ Published p (p.pay funds).state m := by
  let g := (p.pay funds).state
  have ran : NativeGrow14.fold p.operands p.growth p.emitted = some g :=
    NativePaidGrowth14.fold_success success
  obtain ⟨a, loc, unborrowed⟩ := owned
  obtain ⟨found, oldPlace⟩ := NativeLoan14.locate_sound loc
  obtain ⟨head, _, id⟩ := NativeGrow14.fold_identity ran
  have initCurrent := (NativeSet14.read_spec ready.empty).1
  have nowCurrent := (NativeSet14.read_spec (NativeDotGrowth14.complete ready success).2.returned).1
  have epochOld : p.growth.slot.region.epoch = p.result.epoch := by
    have eq := initCurrent.2.2.1
    rw [ready.outputLocation] at eq
    exact eq
  have epochNew : g.slot.region.epoch = g.slot.place.epoch := nowCurrent.2.2.1
  have addr : g.slot.place.header = p.result.address := by
    simpa only [ready.outputLocation,view] using head
  have identity : g.slot.place.owner = p.result.id := by
    simpa only [ready.outputLocation,view] using id
  have qView : view (resultPlace p g) = g.slot.place := by
    change NativeSet14.View.mk p.result.address p.result.id g.slot.region.epoch = g.slot.place
    rw [← addr,← identity,epochNew]
  have forward : p.result.epoch ≤ (resultPlace p g).epoch := by
    rw [← epochOld]
    exact fold_epoch ran
  let b := {a with epoch := (resultPlace p g).epoch, payload := some g.slot.region}
  let m := store p.memory p.result.address (some b)
  have bPlace : place p.result.address b = resultPlace p g := by
    have eq := congrArg Place.id oldPlace
    simp [place,b,resultPlace] at eq ⊢
    exact eq
  have reg : registered m (resultPlace p g) = some g.slot.region := by
    have located := NativeLoan14.locate_eq m p.result.address (resultPlace p g) b
      (NativeLoan14.store_here ..)
    rw [ite_eq_left bPlace] at located
    simpa [registered,resultPlace,b] using
      congrArg (fun x => x.bind Allocation.payload) located
  have frame : NativeLoan14.PreservesElsewhere p.memory m p.result.address :=
    fun q away => NativeLoan14.store_elsewhere _ _ q _ away
  refine ⟨m,by change publish p g = some m; simp [publish,loc,unborrowed,qView,forward,m,b],
    ⟨⟨NativeLoan14.existing_store_idsValid ready.heap.registry.1 found rfl,?_⟩,reg,qView,?_,rfl,frame⟩⟩
  · intro q c hit
    by_cases here : q = p.result.address
    · subst q
      change m.atAddress p.result.address = some c at hit
      rw [show m.atAddress p.result.address = some b from NativeLoan14.store_here ..] at hit
      cases hit
      exact (show MirBorrow14.Valid (NativeLoan14.project a) from ready.heap.registry.2 _ _ found)
    · exact ready.heap.registry.2 _ _ ((frame q here).symm.trans hit)
  · apply NativeHistory14.transition found
    refine ⟨rfl,?_,fun _ _ retired => retired⟩
    have eq := congrArg Place.epoch oldPlace
    change a.epoch = p.result.epoch at eq
    simpa [b,eq] using forward

/-- The preparation owns slots 3 and 9 and introduces exactly their call
loans. Slots 6 and 0 are empty at the call cut. -/
structure Sources (p : Prepared) : Prop where
  resultOwned : NativeClassEntry14.Owned p.memory p.result
  leftOnly : ∃ a, locateLoan p.memory p.leftLoan.place.address p.leftLoan = some a ∧
    a.stack = [p.leftLoan.loan]
  rightOnly : ∃ a, locateLoan p.memory p.rightLoan.place.address p.rightLoan = some a ∧
    a.stack = [p.rightLoan.loan]
  leftLocal : p.frame 3 = .initialized (.owned p.leftLoan.place)
  rightLocal : p.frame 9 = .initialized (.owned p.rightLoan.place)
  movedReceiver : p.frame 7 = .moved
  resultVacant : (p.frame 6).value = none
  returnVacant : (p.frame 0).value = none

def retire (m : Memory) (ptr : Pointer) : Option Memory := do
  let cleared ← release m ptr.place.address ptr
  free cleared ptr.place.address ptr.place

private theorem retire_exact {m ptr}
    (valid : NativeRegistry14.Valid m)
    (only : ∃ a, locateLoan m ptr.place.address ptr = some a ∧ a.stack = [ptr.loan]) :
    ∃ after, retire m ptr = some after ∧ NativeRegistry14.Valid after ∧ Future m after ∧
      Gone after ptr.place ∧ after.atAddress ptr.place.address = none ∧ after.nextId = m.nextId ∧
      NativeLoan14.PreservesElsewhere m after ptr.place.address := by
  obtain ⟨a, active, single⟩ := only
  obtain ⟨_, eq, _⟩ := NativeLoan14.locateLoan_sound active
  let b := {a with stack := a.stack.tail}
  let middle := store m ptr.place.address (some b)
  let after := store middle ptr.place.address none
  have released : release m ptr.place.address ptr = some middle := by
    simp [release,active,middle,b]
  have loc := NativeLoan14.locate_eq middle ptr.place.address ptr.place b
    (NativeLoan14.store_here ..)
  have freed : free middle ptr.place.address ptr.place = some after := by
    rw [ite_eq_left (show place ptr.place.address b = ptr.place from eq)] at loc
    simp [free,loc,b,single,after]
  have midValid := NativeRegistry14.release_valid valid released
  obtain ⟨_,absent,counter,other⟩ := NativeLoan14.free_spec freed
  exact ⟨after,by simp [retire,released,freed],NativeRegistry14.free_valid midValid freed,
    (NativeHistory14.released released).trans (NativeHistory14.freed freed),
    NativeHistory14.free_gone midValid freed,absent,counter,
    fun q away => (other q away).trans (NativeLoan14.store_elsewhere _ _ q _ away)⟩

def finish (p : Prepared) (g : NativeGrow14.State) : Option Returned := do
  let m ← publish p g
  let result := resultPlace p g
  let frame ← ownLocal p.frame 6 result
  let .owned left ← (frame 3).value | none
  if left ≠ p.leftLoan.place then none else
    let m ← retire m p.leftLoan
    let frame ← moveLocal (setCell frame 3 .moved) 6 3
    let .owned right ← (frame 9).value | none
    if right ≠ p.rightLoan.place then none else
      let m ← retire m p.rightLoan
      let frame ← moveLocal (setCell (setCell frame 9 .moved) 8 .moved) 3 0
      let bytes := clear (clear g.bytes left p.left.region) right p.right.region
      return ⟨⟨bytes,m⟩,frame,result,8⟩

def run (p : Prepared) (funds : Nat) : Option Returned :=
  let paid := p.pay funds
  if paid.stop.isNone then finish p paid.state else none

private theorem receiver_view {m ptr a}
    (resolved : NativeTransfer14.receiver m ptr = some a) :
    a.place = view ptr.place := by
  unfold NativeTransfer14.receiver at resolved
  split at resolved
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp resolved
    cases eq
    rfl
  · contradiction

private theorem apart_addr {a b : NativeDomain14.Slot} (sep : NativeDomain14.apart a b) :
    a.place.header ≠ b.place.header := by
  have hh := sep.2.1
  unfold NativeBinary14.disjoint at hh
  omega

private theorem only_frame {m t : Memory} {ptr : Pointer}
    (only : ∃ a, locateLoan m ptr.place.address ptr = some a ∧ a.stack = [ptr.loan])
    (same : t.atAddress ptr.place.address = m.atAddress ptr.place.address) :
    ∃ a, locateLoan t ptr.place.address ptr = some a ∧ a.stack = [ptr.loan] := by
  simpa only [locateLoan,locate,same] using only

private theorem fold_apart {operands s xs out}
    (ran : NativeGrow14.fold operands s xs = some out)
    (initial : NativeGrow14.allApart operands s.slot = true) :
    NativeGrow14.allApart operands out.slot = true := by
  induction xs generalizing s with
  | nil => cases ran; exact initial
  | cons x xs ih =>
    obtain ⟨_, one, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih rest (NativeGrow14.push_apart one).2

structure Effect (p : Prepared) (funds : Nat) (out : Returned) : Prop where
  registry : NativeRegistry14.Valid out.state.owners
  future : Future p.memory out.state.owners
  nextId : out.state.owners.nextId = p.memory.nextId
  result : out.result = resultPlace p (p.pay funds).state
  region : registered out.state.owners out.result = some (p.pay funds).state.slot.region
  value : NativeNormalize14.read out.state.bytes out.state.owners out.result = some p.emitted
  block : out.block = 8
  stack : out.frame 0 = .initialized (.owned out.result) ∧
    out.frame 3 = .moved ∧ out.frame 6 = .moved ∧ out.frame 7 = .moved ∧
    out.frame 8 = .moved ∧ out.frame 9 = .moved
  stackFrame : ∀ q, q ≠ 0 → q ≠ 3 → q ≠ 6 → q ≠ 8 → q ≠ 9 → out.frame q = p.frame q
  leftGone : Gone out.state.owners p.leftLoan.place
  rightGone : Gone out.state.owners p.rightLoan.place
  memoryFrame : ∀ q, q ≠ p.result.address → q ≠ p.leftLoan.place.address →
    q ≠ p.rightLoan.place.address → out.state.owners.atAddress q = p.memory.atAddress q
  bytes : out.state.bytes =
    clear (clear (p.pay funds).state.bytes p.leftLoan.place p.left.region)
      p.rightLoan.place p.right.region

theorem succeeds {before kept mode p funds} (ready : Ready before kept mode p)
    (sources : Sources p) (success : (p.pay funds).stop = none) :
    ∃ out, run p funds = some out ∧ Effect p funds out := by
  let g := (p.pay funds).state
  let q := resultPlace p g
  have ran : NativeGrow14.fold p.operands p.growth p.emitted = some g :=
    NativePaidGrowth14.fold_success success
  obtain ⟨m,published,pub⟩ := publish_paid ready success sources.resultOwned
  obtain ⟨ab,ad,bd⟩ := ready.separated
  have lView := receiver_view ready.leftResolved
  have rView := receiver_view ready.rightResolved
  have apartLR : p.leftLoan.place.address ≠ p.rightLoan.place.address := by
    simpa only [lView,rView,view] using apart_addr ab
  have apartLD : p.leftLoan.place.address ≠ p.result.address := by
    simpa only [lView,ready.outputLocation,view] using apart_addr ad
  have apartRD : p.rightLoan.place.address ≠ p.result.address := by
    simpa only [rView,ready.outputLocation,view] using apart_addr bd
  obtain ⟨mLeft,retLeft,leftRegistry,leftFuture,leftGone,_,leftCounter,leftFrame⟩ :=
    retire_exact pub.registry (only_frame sources.leftOnly (pub.frame _ apartLD))
  obtain ⟨mRight,retRight,rightRegistry,rightFuture,rightGone,_,rightCounter,rightFrame⟩ :=
    retire_exact leftRegistry (only_frame sources.rightOnly
      ((leftFrame _ (Ne.symm apartLR)).trans (pub.frame _ apartRD)))
  have regFrame : mRight.atAddress q.address = m.atAddress q.address :=
    (rightFrame _ (Ne.symm apartRD)).trans (leftFrame _ (Ne.symm apartLD))
  have reg : registered mRight q = some g.slot.region :=
    (NativeHeapGuard14.registered_frame regFrame).trans pub.registration
  have apartInitial : NativeGrow14.allApart p.operands p.growth.slot = true := by
    apply (NativeGrow14.allApart_iff _ _).mpr
    simp [Prepared.operands,ad,bd]
  have apartFinal := (NativeGrow14.allApart_iff _ _).mp (fold_apart ran apartInitial)
  have apartLeft : NativeDomain14.apart ⟨p.left.region,view p.leftLoan.place⟩ ⟨g.slot.region,view q⟩ := by
    have sep := apartFinal p.left (by simp [Prepared.operands])
    change NativeBinary14.separate p.left.region p.left.place g.slot.region g.slot.place at sep
    rw [lView, ← show view q = g.slot.place from pub.location] at sep
    exact sep
  have apartRight : NativeDomain14.apart ⟨p.right.region,view p.rightLoan.place⟩ ⟨g.slot.region,view q⟩ := by
    have sep := apartFinal p.right (by simp [Prepared.operands])
    change NativeBinary14.separate p.right.region p.right.place g.slot.region g.slot.place at sep
    rw [rView, ← show view q = g.slot.place from pub.location] at sep
    exact sep
  let bytes := clear (clear g.bytes p.leftLoan.place p.left.region)
    p.rightLoan.place p.right.region
  have grows : NativeSet14.read g.bytes g.slot.region (view q) = some p.emitted := by
    rw [pub.location]
    exact (NativeDotGrowth14.complete ready success).2.returned
  have keptRead := NativeHeapGuard14.read_frame grows (out := bytes) (by
    intro j inside
    have noL := NativeDomainOwners14.apart_footprint
      (show NativeDomain14.apart ⟨g.slot.region,view q⟩ ⟨p.left.region,view p.leftLoan.place⟩ from
        ⟨Ne.symm apartLeft.1,NativeGrow14.disjoint_symm apartLeft.2.1,
          NativeGrow14.disjoint_symm apartLeft.2.2.2.1,
          NativeGrow14.disjoint_symm apartLeft.2.2.1,
          NativeGrow14.disjoint_symm apartLeft.2.2.2.2⟩) inside
    have noR := NativeDomainOwners14.apart_footprint
      (show NativeDomain14.apart ⟨g.slot.region,view q⟩ ⟨p.right.region,view p.rightLoan.place⟩ from
        ⟨Ne.symm apartRight.1,NativeGrow14.disjoint_symm apartRight.2.1,
          NativeGrow14.disjoint_symm apartRight.2.2.2.1,
          NativeGrow14.disjoint_symm apartRight.2.2.1,
          NativeGrow14.disjoint_symm apartRight.2.2.2.2⟩) inside
    simp [bytes,clear,noL,noR])
  let initialFrame := setCell p.frame 6 (.initialized (.owned q))
  let movedResult := setCell (setCell (setCell initialFrame 3 .moved) 6 .moved)
    3 (.initialized (.owned q))
  let frame := setCell (setCell (setCell (setCell movedResult 9 .moved) 8 .moved)
    3 .moved) 0 (.initialized (.owned q))
  let out : Returned := ⟨⟨bytes,mRight⟩,frame,q,8⟩
  have ranReturn : finish p g = some out := by
    change publish p g = some m at published
    have at0 := sources.returnVacant
    simp only [Cell.value] at at0
    simp [finish,published,ownLocal,moveLocal,NativeFrame14.init,NativeFrame14.fetch,
      localFrame,NativeFrame14.Region.locate,setCell,sources.leftLocal,
      sources.resultVacant,retLeft,retRight,out,frame,movedResult,initialFrame,bytes,q] ;
      simp [Cell.value,setCell,sources.rightLocal,at0]
  refine ⟨out,by simpa [run,success] using ranReturn,
    ⟨rightRegistry,pub.future.trans (leftFuture.trans rightFuture),
      rightCounter.trans (leftCounter.trans pub.nextId),rfl,reg,?_,rfl,?_,?_,
      leftGone.later rightFuture,rightGone,?_,rfl⟩⟩
  · change NativeNormalize14.read bytes mRight q = some p.emitted
    simp [NativeNormalize14.read,reg,keptRead]
  · simp [out,frame,movedResult,initialFrame,setCell,sources.movedReceiver]
  · intro j h0 h3 h6 h8 h9
    simp [out,frame,movedResult,initialFrame,setCell,h0,h3,h6,h8,h9]
  · intro j hd hl hr
    exact (rightFrame j hr).trans ((leftFrame j hl).trans (pub.frame j hd))

theorem Image.execution (im : Image raw manifest) {before kept mode p funds}
    (ready : Ready before kept mode p) (sources : Sources p)
    (success : (p.pay funds).stop = none) :
    ∃ out, run p funds = some out ∧ Effect p funds out ∧
      out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode false) ∧
      (im.calls.raw.capture.image.splitOn "\n")[29918-1]? =
        some NativeDomainOwners14.dotSite.render ∧
      ∀ row, ∀ (_mem : row ∈ rows),
        (im.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  obtain ⟨out, ran, effect⟩ := succeeds ready sources success
  refine ⟨out,ran,effect,?_,NativeDotGrowth14.call_row im.calls,im.lines⟩
  rw [NativeDomainOwners14.State.read_words,effect.value]
  change some (p.emitted.map MirNormalization14.project) = _
  rw [Prepared.emitted,NativeSubtract14.subtractWords_project,
    ready.leftValue,ready.rightValue]
  rfl

end RegexRel.SourceMatch.Trust.NativeDotReturn14
