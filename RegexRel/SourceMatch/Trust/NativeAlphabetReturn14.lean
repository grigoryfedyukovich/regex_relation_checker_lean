module

public import RegexRel.SourceMatch.Trust.NativeAlphabetGrowthEntry14
public import RegexRel.SourceMatch.Trust.NativeDotReturnEntry14
public import RegexRel.SourceMatch.Trust.NativeAlphabetLoans14

/-! Publish the grown vector into the reserved header and execute the
wrapper's normal return. The domain temporary is dropped. The raw class
owner remains in caller storage when its shared loan is released. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetReturn14

open NativeAlphabetGrowth14 (Prepared Ready emitted)
open NativeAlphabetHeld14 (Arguments)
open NativeDomainOwners14 (Returned ownLocal domainLocal borrowLocal localFrame)
open NativeFrame14 (Cell setCell)
open NativeLoan14 (Place Pointer locate locateLoan place store release)
open NativeNormalize14 (Memory registered view clear)
open NativeClassEntry14 (Owned)
open NativeHistory14 (Future Gone)
open NativeDotReturnEntry14 (Single)

def rows : Bool → List (Nat × String)
  | false => [(30688,"        _6 = &_3;"),
      (30692,"    bb4: {"),
      (30693,"        drop(_3) -> [return: bb5, unwind unreachable];"),
      (30696,"    bb5: {"),(30697,"        return;")]
  | true => [(30723,"        _3 = &_4;"),
      (30727,"    bb4: {"),
      (30728,"        drop(_4) -> [return: bb5, unwind unreachable];"),
      (30731,"    bb5: {"),(30732,"        return;")]

def checked (image : List String) : Bool :=
  ([false,true].flatMap rows).all fun (line,row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  entry : NativeAlphabetGrowthEntry14.Input raw manifest
  bound : checked (entry.calls.raw.capture.image.splitOn "\n") = true

def check (entry : NativeAlphabetGrowthEntry14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (entry.calls.raw.capture.image.splitOn "\n") then some ⟨entry,h⟩ else none

theorem Image.lines (im : Image raw manifest) (clip : Bool) :
    ∀ row, ∀ (_mem : row ∈ rows clip),
      (im.entry.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row mem
  apply eq_of_beq
  exact List.all_eq_true.mp im.bound row
    (List.mem_flatMap.mpr ⟨clip,by cases clip <;> simp,mem⟩)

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
  region : registered m (resultPlace p g) = some g.slot.region
  view : view (resultPlace p g) = g.slot.place
  owner : Owned m (resultPlace p g)
  future : Future p.memory m
  count : m.nextId = p.memory.nextId
  frame : NativeLoan14.PreservesElsewhere p.memory m p.result.address

theorem publish_paid {before kept index p clip funds} (ready : Ready before kept index p)
    (success : (p.pay clip funds).stop = none) (owned : Owned p.memory p.result) :
    ∃ m, publish p (p.pay clip funds).state = some m ∧ Published p (p.pay clip funds).state m := by
  let g := (p.pay clip funds).state
  have ran : NativeGrow14.fold [p.a,p.b] p.growth (emitted clip p.xs p.ys) = some g :=
    NativePaidGrowth14.fold_success success
  obtain ⟨a,loc,unborrowed⟩ := owned
  obtain ⟨found,oldPlace⟩ := NativeLoan14.locate_sound loc
  obtain ⟨head,_,id⟩ := NativeGrow14.fold_identity ran
  have output := NativeGrow14.fold_exact ready.empty ran
  have initCurrent := (NativeSet14.read_spec ready.empty).1
  have nowCurrent := (NativeSet14.read_spec output).1
  have oldEpoch : p.growth.slot.region.epoch = p.result.epoch := by
    have eq := initCurrent.2.2.1
    rw [ready.outputView] at eq
    exact eq
  have addr : g.slot.place.header = p.result.address := by
    simpa only [ready.outputView,view] using head
  have idEq : g.slot.place.owner = p.result.id := by
    simpa only [ready.outputView,view] using id
  have qView : view (resultPlace p g) = g.slot.place := by
    change NativeSet14.View.mk p.result.address p.result.id g.slot.region.epoch = g.slot.place
    rw [← addr,← idEq,nowCurrent.2.2.1]
  have forward : p.result.epoch ≤ (resultPlace p g).epoch := by
    rw [← oldEpoch]
    exact NativeDotReturn14.fold_epoch ran
  let b := {a with epoch := (resultPlace p g).epoch, payload := some g.slot.region}
  let m := store p.memory p.result.address (some b)
  have idOld := congrArg Place.id oldPlace
  have bPlace : place p.result.address b = resultPlace p g := by
    simp [place,b,resultPlace] at idOld ⊢
    exact idOld
  have located : locate m p.result.address (resultPlace p g) = some b := by
    rw [NativeLoan14.locate_eq m p.result.address _ b (NativeLoan14.store_here ..),
      ite_eq_left bPlace]
  have reg : registered m (resultPlace p g) = some g.slot.region := by
    change (locate m p.result.address (resultPlace p g)).bind _ = _
    simp [located,b]
  have frame : NativeLoan14.PreservesElsewhere p.memory m p.result.address :=
    fun q away => NativeLoan14.store_elsewhere _ _ q _ away
  refine ⟨m,?_,⟨⟨NativeLoan14.existing_store_idsValid ready.heap.registry.1 found rfl,?_⟩,
    reg,qView,⟨b,located,unborrowed⟩,?_,rfl,frame⟩⟩
  · change publish p g = some m
    simp [publish,loc,unborrowed,qView,forward,m,b]
  · intro q c hit
    by_cases here : q = p.result.address
    · subst q
      rw [show m.atAddress p.result.address = some b from NativeLoan14.store_here ..] at hit
      cases hit
      exact (show MirBorrow14.Valid (NativeLoan14.project a) from ready.heap.registry.2 _ _ found)
    · exact ready.heap.registry.2 _ _ ((frame q here).symm.trans hit)
  · apply NativeHistory14.transition found
    refine ⟨rfl,?_,fun _ _ retired => retired⟩
    have eq := congrArg Place.epoch oldPlace
    change a.epoch = p.result.epoch at eq
    simpa [b,eq] using forward

def domainRegion (clip : Bool) (p : Prepared) : NativeSet14.Region :=
  if clip then p.b.region else p.a.region

def finish (clip : Bool) (args : Arguments) (p : Prepared) (g : NativeGrow14.State) :
    Option Returned := do
  let m ← publish p g
  let result := resultPlace p g
  let frame ← ownLocal p.frame 0 result
  let .owned domain ← (frame (domainLocal clip)).value | none
  if domain = args.domain ∧ domain = args.domainLoan.place then
    let m ← NativeDotReturn14.retire m args.domainLoan
    let m ← release m args.accLoan.place.address args.accLoan
    let frame := setCell (setCell (setCell frame (domainLocal clip) .moved)
      (borrowLocal clip) .moved) 1 .moved
    return ⟨⟨clear g.bytes domain (domainRegion clip p),m⟩,frame,result,5⟩
  else none

def run (clip : Bool) (args : Arguments) (p : Prepared) (funds : Nat) : Option Returned :=
  let paid := p.pay clip funds
  if paid.stop.isNone then finish clip args p paid.state else none

structure Sources (args : Arguments) (p : Prepared) : Prop where
  result : Owned p.memory p.result
  domain : Single p.memory args.domainLoan
  acc : Single p.memory args.accLoan

private theorem release_exact {m : Memory} {ptr : Pointer}
    (reg : NativeRegistry14.Valid m) (single : Single m ptr) :
    ∃ after, release m ptr.place.address ptr = some after ∧
      NativeRegistry14.Valid after ∧ Future m after ∧ Owned after ptr.place ∧
      NativeHistory14.Expired after ptr ∧ after.nextId = m.nextId ∧
      NativeLoan14.PreservesElsewhere m after ptr.place.address := by
  obtain ⟨a,loc,one⟩ := single
  obtain ⟨_,id,_⟩ := NativeLoan14.locateLoan_sound loc
  let b := {a with stack := a.stack.tail}
  let after := store m ptr.place.address (some b)
  have done : release m ptr.place.address ptr = some after := by simp [release,loc,after,b]
  have located := NativeLoan14.locate_eq after ptr.place.address ptr.place b (NativeLoan14.store_here ..)
  rw [ite_eq_left (show place ptr.place.address b = ptr.place from id)] at located
  exact ⟨after,done,NativeRegistry14.release_valid reg done,NativeHistory14.released done,
    ⟨b,located,by simp [b,one]⟩,NativeHistory14.release_expired reg done,rfl,
    fun j away => NativeLoan14.store_elsewhere _ _ _ _ away⟩

private theorem retire_exact {m ptr}
    (valid : NativeRegistry14.Valid m) (single : Single m ptr) :
    ∃ after, NativeDotReturn14.retire m ptr = some after ∧ NativeRegistry14.Valid after ∧
      Future m after ∧ Gone after ptr.place ∧ after.nextId = m.nextId ∧
      NativeLoan14.PreservesElsewhere m after ptr.place.address := by
  obtain ⟨middle,released,midValid,first,own,_,count,frame⟩ := release_exact valid single
  obtain ⟨a,loc,empty⟩ := own
  let after := store middle ptr.place.address none
  have freed : NativeLoan14.free middle ptr.place.address ptr.place = some after := by
    simp [NativeLoan14.free,loc,empty,after]
  exact ⟨after,by simp [NativeDotReturn14.retire,released,freed],
    NativeRegistry14.free_valid midValid freed,first.trans (NativeHistory14.freed freed),
    NativeHistory14.free_gone midValid freed,count,
    fun j away => (NativeLoan14.store_elsewhere _ _ _ _ away).trans (frame j away)⟩

theorem receiver_view {m ptr a} (resolved : NativeTransfer14.receiver m ptr = some a) :
    a.place = view ptr.place := by
  unfold NativeTransfer14.receiver at resolved
  split at resolved
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp resolved
    cases eq
    rfl
  · contradiction

theorem slot_addresses {before kept index p} (ready : Ready before kept index p) :
    p.left.place.address ≠ p.right.place.address ∧ p.left.place.address ≠ p.result.address ∧
    p.right.place.address ≠ p.result.address := by
  obtain ⟨ab,ad,bd⟩ := ready.apart
  have left := receiver_view ready.leftResolved
  have right := receiver_view ready.rightResolved
  refine ⟨?_,?_,?_⟩
  · exact NativeDomainOwners14.apart_address (by
      change NativeBinary14.separate p.a.region p.a.place p.b.region p.b.place at ab
      rw [left,right] at ab
      exact ab)
  · exact NativeDomainOwners14.apart_address (by
      change NativeBinary14.separate p.a.region p.a.place p.growth.slot.region p.growth.slot.place at ad
      rw [left,ready.outputView] at ad
      exact ad)
  · exact NativeDomainOwners14.apart_address (by
      change NativeBinary14.separate p.b.region p.b.place p.growth.slot.region p.growth.slot.place at bd
      rw [right,ready.outputView] at bd
      exact bd)

structure Effect (clip : Bool) (args : Arguments) (p : Prepared) (funds : Nat)
    (out : Returned) : Prop where
  result : out.result = resultPlace p (p.pay clip funds).state
  registered : registered out.state.owners out.result = some (p.pay clip funds).state.slot.region
  outputView : view out.result = (p.pay clip funds).state.slot.place
  owned : Owned out.state.owners out.result
  rawOwned : Owned out.state.owners args.accLoan.place
  rawExpired : NativeHistory14.Expired out.state.owners args.accLoan
  domainGone : Gone out.state.owners args.domain
  registry : NativeRegistry14.Valid out.state.owners
  future : Future p.memory out.state.owners
  count : out.state.owners.nextId = p.memory.nextId
  rawRegion : NativeNormalize14.registered out.state.owners args.accLoan.place =
    NativeNormalize14.registered p.memory args.accLoan.place
  memoryFrame : ∀ j, j ≠ p.result.address → j ≠ args.domain.address →
    j ≠ args.accLoan.place.address → out.state.owners.atAddress j = p.memory.atAddress j
  bytes : out.state.bytes = clear (p.pay clip funds).state.bytes args.domain (domainRegion clip p)
  block : out.block = 5
  frame : out.frame 0 = .initialized (.owned out.result) ∧
    out.frame (domainLocal clip) = .moved ∧ out.frame (borrowLocal clip) = .moved ∧ out.frame 1 = .moved

theorem succeeds {s raw kept mode domainIndex index clip args words p funds}
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (entered : NativeAlphabetGrowthEntry14.Entered args kept clip mode index words p)
    (sources : Sources args p) (success : (p.pay clip funds).stop = none) :
    ∃ out, run clip args p funds = some out ∧ Effect clip args p funds out := by
  let g := (p.pay clip funds).state
  let q := resultPlace p g
  obtain ⟨m,published,pub⟩ := publish_paid entered.admitted.ready success sources.result
  obtain ⟨ab,ad,bd⟩ := slot_addresses entered.admitted.ready
  have rawAway : args.accLoan.place.address ≠ p.result.address := by
    cases clip
    · simpa [entered.right,NativeAlphabetHeld14.Arguments.right] using bd
    · exact (show args.accLoan.place.address ≠ p.result.address by
        simpa [entered.left,NativeAlphabetHeld14.Arguments.left] using ad)
  have domAway : args.domainLoan.place.address ≠ p.result.address := by
    cases clip
    · simpa [entered.left,NativeAlphabetHeld14.Arguments.left] using ad
    · simpa [entered.right,NativeAlphabetHeld14.Arguments.right] using bd
  have distinct : args.accLoan.place.address ≠ args.domainLoan.place.address := by
    cases clip
    · exact Ne.symm (by simpa [entered.left,entered.right,NativeAlphabetHeld14.Arguments.left,
        NativeAlphabetHeld14.Arguments.right] using ab)
    · simpa [entered.left,entered.right,NativeAlphabetHeld14.Arguments.left,
        NativeAlphabetHeld14.Arguments.right] using ab
  obtain ⟨mDom,retired,domReg,domFuture,domGone,domCount,domFrame⟩ :=
    retire_exact pub.registry (sources.domain.frame (pub.frame _ domAway))
  have rawSame := (domFrame _ distinct).trans (pub.frame _ rawAway)
  obtain ⟨mRaw,released,registry,rawFuture,rawOwned,rawExpired,rawCount,rawFrame⟩ :=
    release_exact domReg (sources.acc.frame rawSame)
  have destSame : mRaw.atAddress q.address = m.atAddress q.address :=
    (rawFrame _ (Ne.symm rawAway)).trans (domFrame _ (Ne.symm domAway))
  have rawReg := (NativeDomainOwners14.release_owner released _).trans
    (NativeHeapGuard14.registered_frame rawSame)
  have dLoc : p.frame (domainLocal clip) = .initialized (.owned args.domain) := by
    cases clip <;> simpa [entered.frame,NativeSetCall14.moved,NativeDomainOwners14.alphabetSite,
      NativeDomainOwners14.complementSite,NativeDomainOwners14.clippedSite,localFrame,
      domainLocal,setCell] using held.frameOwner
  have vacancy : (p.frame 0).value = none := by
    cases clip <;> simpa [entered.frame,NativeSetCall14.moved,NativeDomainOwners14.alphabetSite,
      NativeDomainOwners14.complementSite,NativeDomainOwners14.clippedSite,localFrame,
      setCell] using held.frameDest
  let frame := setCell (setCell (setCell (setCell p.frame 0 (.initialized (.owned q)))
    (domainLocal clip) .moved) (borrowLocal clip) .moved) 1 .moved
  let out : Returned := ⟨⟨clear g.bytes args.domain (domainRegion clip p),mRaw⟩,frame,q,5⟩
  have finished : finish clip args p g = some out := by
    change publish p g = some m at published
    have inst : ownLocal p.frame 0 q = some (setCell p.frame 0 (.initialized (.owned q))) := by
      simp [ownLocal,NativeFrame14.init,localFrame,NativeFrame14.Region.locate,vacancy]
    have dv : (p.frame (domainLocal clip)).value = some (.owned args.domain) := by
      simp [dLoc,Cell.value]
    cases clip <;> simp [domainLocal] at dv <;>
      simp [finish,published,inst,setCell,domainLocal,dv,held.domainPlace,retired,released,out,frame,q]
  refine ⟨out,by simpa [run,success] using finished,
    ⟨rfl,(NativeHeapGuard14.registered_frame destSame).trans pub.region,pub.view,
      pub.owner.frame destSame,rawOwned,rawExpired,held.domainPlace ▸ domGone.later rawFuture,registry,
      pub.future.trans (domFuture.trans rawFuture),rawCount.trans (domCount.trans pub.count),
      rawReg,?_,rfl,rfl,?_⟩⟩
  · intro j a b c
    rw [← held.domainPlace] at b
    exact (rawFrame j c).trans ((domFrame j b).trans (pub.frame j a))
  · cases clip <;> simp [out,frame,domainLocal,borrowLocal,setCell]

theorem reservation {clip before frame kept index bank p}
    (ran : NativeAlphabetGrowth14.prepare clip before frame kept index bank = some p) :
    p.memory.nextId = before.owners.nextId+1 ∧
    before.owners.atAddress p.result.address = none ∧
    NativeLoan14.PreservesElsewhere before.owners p.memory p.result.address := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨collected,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  rcases collected with ⟨vals,after⟩
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_,_⟩,allocated,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec allocated
    unfold NativeHeapGuard14.allocatePublish at allocated
    obtain ⟨⟨_,_⟩,allocation,tail⟩ := Option.bind_eq_some_iff.mp allocated
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨vacant,placeEq,_,counter,elsewhere⟩ := NativeLoan14.allocate_spec allocation
    refine ⟨counter,?_,?_⟩
    · simpa only [placeEq] using vacant
    · simpa only [placeEq] using elsewhere
  · contradiction

theorem sources {s raw kept mode domainIndex index clip args words p}
    (heldRan : NativeAlphabetHeld14.prepare s raw mode domainIndex clip = some args)
    (entered : NativeAlphabetGrowthEntry14.Entered args kept clip mode index words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (NativeSuffix14.data index)
        (NativeAlphabetGrowthEntry14.bound clip mode words) 0) = some p) :
    Sources args p := by
  obtain ⟨acc,dom⟩ := NativeAlphabetLoans14.single heldRan
  obtain ⟨_,vacant,frame⟩ := reservation growthRan
  have lift {ptr : Pointer} (one : Single args.state.owners ptr) : Single p.memory ptr := by
    obtain ⟨a,loc,oneLoan⟩ := one
    have found := (NativeLoan14.locateLoan_sound loc).1
    exact Single.frame ⟨a,loc,oneLoan⟩ (frame _ (by
      intro same
      rw [same,vacant] at found
      contradiction))
  exact ⟨⟨_,entered.admitted.ready.resultLocated,rfl⟩,lift dom,lift acc⟩

theorem returns {s raw kept mode domainIndex index clip args words p funds}
    (heldRan : NativeAlphabetHeld14.prepare s raw mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (entered : NativeAlphabetGrowthEntry14.Entered args kept clip mode index words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (NativeSuffix14.data index)
        (NativeAlphabetGrowthEntry14.bound clip mode words) 0) = some p)
    (success : (p.pay clip funds).stop = none) :
    ∃ out, run clip args p funds = some out ∧ Effect clip args p funds out :=
  succeeds held entered (sources heldRan entered growthRan) success

end RegexRel.SourceMatch.Trust.NativeAlphabetReturn14
