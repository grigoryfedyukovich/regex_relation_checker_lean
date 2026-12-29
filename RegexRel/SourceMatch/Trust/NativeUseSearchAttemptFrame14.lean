module

public import RegexRel.SourceMatch.Trust.NativeUseSearchActivationCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchCensus14
public import RegexRel.SourceMatch.Trust.NativeUseSearchPublishFrame14

/-! A candidate preserves the entire arena, the compiled graph and
    additional caller reservations. Its two direct local writes and
    the subsequent key and successor writes are checked separately. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchAttemptFrame14

open NativeDomainOwners14 (State)
open NativeUseSearchBootCheck14 (above_avoids below)
open NativeUseSearchLayoutCheck14 (Avoids Covered Range avoids_of_separated separated successorWrites)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (GraphsAt)
open NativeUseSearchReadCheck14 (counterWrite graphs owned pointerWrite)
open NativeUseSearchRegister14 (child outcomeState)
open NativeUseSearchScan14 (Context Cursor head)
open NativeUseSearchScanPlan14 (CursorAt Prepared)
open NativeUseSearchWriteCheck14 (avoids_key keyWrites)
open RustSearchMachine (Key Query)
open SourceRelation.Checked.CapturedKeys14 (Image)
open VecHeader14 (Header)

def direct {query : Query} (ctx : Context query) : List Range :=
  [pointerWrite ctx.layout,counterWrite ctx.layout]

def reservation {query : Query} (ctx : Context query) (cursor : Cursor) (q : NativeUseSearchQueue14.Descriptor)
    (h : Header) (key : Key query) : List Range :=
  let allocation := ctx.allocation cursor.observations
  (keyWrites allocation.temporary query key ++ keyWrites allocation.visited query key) ++
    successorWrites allocation.successor query ctx.layout.storage.table ctx.layout.storage.queue h q

structure Preserved {query : Query} (ctx : Context query) (cursor : Cursor) (t : State)
    (places : List NativeLoan14.Place) (limit : Nat) (extra : List Range) : Prop where
  valid : NativeCensus14.Valid t.bytes t.owners places limit
  graphs : GraphsAt t places query ctx.views
  extra : ∀ p, Covered extra p → t.bytes p = cursor.state.bytes p

theorem written_preserves {query : Query} {ctx : Context query} {cursor : Cursor} {t : State}
    {places : List NativeLoan14.Place} {limit : Nat} {writes extra : List Range}
    (valid : NativeCensus14.Valid cursor.state.bytes cursor.state.owners places limit)
    (known : GraphsAt cursor.state places query ctx.views) (size : below limit writes = true)
    (disjoint : separated writes ((owned cursor.state places ++ graphs cursor.state query ctx.views) ++ extra) = true)
    (ownerEq : t.owners = cursor.state.owners)
    (frame : ∀ p, Avoids writes p → t.bytes p = cursor.state.bytes p) :
    Preserved ctx cursor t places limit extra := by
  have same (p : Nat) (part : Covered ((owned cursor.state places ++ graphs cursor.state query ctx.views) ++ extra) p) :
      t.bytes p = cursor.state.bytes p := frame p (avoids_of_separated disjoint part)
  have owners : NativeUseSearchFrames14.Frame cursor.state t places := ⟨ownerEq,fun p part => by
    obtain ⟨r,member,inside⟩ := NativeUseSearchReadCheck14.owned_covered part
    exact same p ⟨r,List.mem_append_left _ (List.mem_append_left _ member),inside⟩⟩
  exact ⟨⟨owners.heap valid.heap,owners.fence valid.fence (fun p high => frame p (above_avoids size high)),
    ownerEq.symm ▸ valid.exact⟩,
    NativeUseSearchFrames14.graphs_frame known valid.heap owners (fun p part => by
      obtain ⟨r,member,inside⟩ := NativeUseSearchReadCheck14.graphs_covered part
      exact same p ⟨r,List.mem_append_left _ (List.mem_append_right _ member),inside⟩),
    fun p covered => by
      obtain ⟨r,member,inside⟩ := covered
      exact same p ⟨r,List.mem_append_right _ member,inside⟩⟩

theorem live {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {cursor : Cursor} {q : NativeUseSearchQueue14.Descriptor}
    {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    {cap deadline limit timeout : Nat} {h : Header} {places : List NativeLoan14.Place}
    {node : RustSearchStorage.Node query} {outcome : NativeUseSearchCommit14.Outcome}
    {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (ready : Prepared ctx cursor q before letter tail cap deadline h places limit timeout node)
    (valid : NativeCensus14.Valid cursor.state.bytes cursor.state.owners places limit)
    (timely : ctx.clock before.observations < deadline)
    (directFrame : separated (direct ctx) extra = true)
    (finalChecks : ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
      NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
        ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
          some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
      below limit (reservation ctx cursor q h key) = true ∧
      separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ extra) = true)
    (executed : head ctx cursor = some (.attempted outcome letter (before.generated+1))) :
    Preserved ctx cursor (outcomeState outcome) places limit extra := by
  have timelyPhysical : ctx.clock cursor.observations < 1000000*timeout := by
    rwa [ready.clock.scale,atCursor.observations]
  obtain ⟨key,computed,_,_⟩ := RustSearchMachine.key_step_correct query ctx.profile node.key ready.valid letter
  obtain ⟨item,t,got,_,_,generated,_,post⟩ :=
    NativeUseSearchGenerate14.run_live im ctx.profile ready.frame ready.read.graph ready.selected
      ready.read.letters ready.clock.word ready.read.generated timelyPhysical ready.fits ready.clock.apart
      ready.counterApart (fun p part => ready.separate p (Or.inl part))
  simp only [computed,Option.map_some,RustSearchExpand.poll] at generated
  have actual := advance.symm ▸ generated
  obtain ⟨next,read,_,_,oldOwners,moveFrame⟩ := NativeUseSearchIterator14.next_some ready.read.letters
  have isItem : next = item := Option.some.inj (Option.some.inj (read.symm.trans got))
  subst next
  let bumped := NativeUseSearchGenerate14.increment item.state ctx.layout.generated before.generated
  have old (p : Nat) (left : NativeUseSearchIterator14.Outside ctx.layout.iterator p)
      (right : NativeUseSearchGenerate14.Outside ctx.layout.generated p) : bumped.bytes p = cursor.state.bytes p :=
    (NativeUseSearchGenerate14.increment_frame right).trans (moveFrame p left)
  have owners : bumped.owners = cursor.state.owners := oldOwners
  have readable : NativeUseSearchGenerate14.Readable bumped places limit ctx.layout.storage.table query ctx.views
      before.store := NativeUseSearchGenerate14.read_frame ready.read.graph owners
        (fun p part => (ready.separate p (Or.inl part)).elim (old p))
  have complete : NativeCensus14.Valid t.bytes t.owners places limit :=
    ⟨post.heap,post.fence,NativeUseSearchCensus14.exact_restored (owners.symm ▸ valid.exact) post⟩
  have keepExtra (p : Nat) (part : Covered extra p) : t.bytes p = cursor.state.bytes p := by
    have away := avoids_of_separated directFrame part
    exact congrFun post.bytes p |>.trans (old p
      (away (pointerWrite ctx.layout) (by simp [direct]))
      (away (counterWrite ctx.layout) (by simp [direct])))
  have keepStore (p : Nat) (part : NativeUseSearchRegister14.Protected cursor.state ctx.layout.storage q
      cursor.addresses query p) : t.bytes p = cursor.state.bytes p :=
    (congrFun post.bytes p).trans ((ready.separate p (Or.inr part)).elim (old p))
  have physical := NativeUseSearchRegister14.state_frame ready.read.physical (fun p part => keepStore p (Or.inl part))
  have bound := SameBytes.word (fun p lo hi => keepStore p (Or.inr ⟨lo,hi⟩)) ready.read.bound
  have header : SameBytes cursor.state.bytes t.bytes ctx.layout.storage.table 24 :=
    fun p lo hi => keepStore p (Or.inl (Or.inl (Or.inl ⟨lo,hi⟩)))
  let writes := ready.writeRoom t key computed actual
  have published : NativeUseSearchRegister14.run keys.program ctx.service query t ctx.layout.storage
      cursor.addresses (ctx.allocation cursor.observations) ctx.parent letter key = some outcome := by
    simp only [head,NativeUseSearchAttempt14.run,actual,program,Bind.bind,Option.bind_some,pure] at executed
    obtain ⟨observed,ran,result⟩ := Option.bind_eq_some_iff.mp executed
    cases result
    exact ran
  have afterOwners : (outcomeState outcome).owners = t.owners := by
    unfold NativeUseSearchRegister14.run at published
    obtain ⟨middle,ran,commit⟩ := Option.bind_eq_some_iff.mp published
    obtain ⟨_,stage,_,_,same,_⟩ := NativeUseSearchRegister14.stage_exact keys writes.room
    cases Option.some.inj (ran.symm.trans stage)
    exact (NativeUseSearchPublishFrame14.commit commit).trans same
  have written := writes
  rw [program] at written
  obtain ⟨u,ran,_,_,frame⟩ := NativeUseSearchRegister14.run_refines keys ctx.service ctx.profile
    ready.selected computed physical bound (header.read_header.trans ready.read.header)
    written.room written.separate ready.visitedRoom ready.queueRoom written.freshGeometry written.retain
  have same := Option.some.inj (ran.symm.trans published)
  subst u
  obtain ⟨size,apart⟩ := finalChecks t key computed actual
  have kept := written_preserves (ctx := ctx) (cursor := ⟨t,[],0⟩) complete (NativeUseSearchPrepare14.graphs_later readable.graphs post)
    size apart afterOwners (fun p safe => frame p (avoids_key safe.left.left) (avoids_key safe.left.right)
      (NativeUseSearchLayoutCheck14.avoids_successor safe.right))
  exact ⟨kept.valid,kept.graphs,fun p hit => (kept.extra p hit).trans (keepExtra p hit)⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchAttemptFrame14
