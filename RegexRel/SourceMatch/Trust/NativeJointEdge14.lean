module

public import RegexRel.SourceMatch.Trust.NativeJointEdgeStore14

/-! The nonempty continuation materializes a transition at a supplied
fresh slot. Reuse the exact buffer address and capacity and recover the
worker's label and target by reading the resulting bytes. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointEdge14

open NativeVecPayStore14 (State withArena Carries)
open NativeJointCursor14 (Active reattach)
open NativeJointLabel14 (Label)
open NativeLoan14 (Place)
open NativeNormalize14 (registered footprint view)
open NativeJointTransition14 (Result Observed)
open NativeJointEdgeStore14 (setTarget)
open NativeJointMove14 (Space)
open NativeHeapGuard14 (fresh checkedAllocatePublish)
open NativeUseClone14 (drop)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open NativeUseAdvance14 (At)
open NativeJointRetire14 (retired)

structure Installed where
  parts : State
  slot : Place

def materialize (s : State) (o : Result) (addr : Nat) : Option Installed := do
  guard (o.branch == 2)
  let .index dst ← o.call.callee 3 | none
  guard (dst < 2^64)
  let a := o.parts.arena
  let r ← registered a.u.owners o.slot
  let words ← NativeSet14.read a.u.bytes r (view o.slot)
  let u ← drop a.u o.slot
  let (q,bytes,m) ← checkedAllocatePublish u.bytes u.owners s.arena.kept addr
    r.data r.capacity words
  let t := setTarget ⟨bytes,m⟩ addr dst
  return ⟨withArena s ⟨t,q :: s.arena.kept,addr+32⟩,q⟩

def edge (rows : List Interval) (norm : RustIntervals.Normalized rows) (dst : Nat) :
    RustNfaArena.Transition := ⟨⟨rows,norm.wellFormed,norm.separated⟩,dst⟩

structure Linked (s : State) (xs : List Expr) (c : Cursor Policy) (loans gen)
    (x : Expr) (rows : List Interval) (norm : RustIntervals.Normalized rows)
    (dst addr : Nat) (o : Result) (z : Installed) : Prop where
  active : Active z.parts xs c loans gen
  original : Label z.parts.arena x rows
  worker : At z.parts.arena.u z.parts.arena.kept addr z.slot (edge rows norm dst)
  keys : z.parts.arena.kept = z.slot :: s.arena.kept
  extension : Carries s.arena z.parts.arena
  partsBuffer : z.parts.buffer = s.buffer
  frontier : z.parts.arena.limit = addr+32
  retired : NativeHistory14.Gone z.parts.arena.u.owners o.slot
  reused : ∃ r t, registered o.parts.arena.u.owners o.slot = some r ∧
    registered z.parts.arena.u.owners z.slot = some t ∧ r.data = t.data ∧
    r.capacity = t.capacity ∧ z.slot.id = o.parts.arena.u.owners.nextId

set_option maxHeartbeats 1500000 in
theorem installed {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {rows : List Interval} {b src dst letters addr} {o : Result}
    (h : Active s xs c loans gen) (out : Observed s xs c loans gen x rows b src dst letters o)
    (nonempty : rows ≠ []) (room : Space o.parts.arena.limit addr) (width : dst < 2^64) :
    ∃ z, materialize s o addr = some z ∧
      Linked s xs c loans gen x rows out.kept.original.normalized dst addr o z := by
  have v := out.history.valid
  obtain ⟨r,words,reg,loaded⟩ := v.heap.live o.slot out.kept.tracked
  obtain ⟨u,exit,_,previous,gone,counter,carry⟩ := retired h out
  obtain ⟨valid,fits,ready,bound⟩ := NativeJointMove14.prepared v out.keys reg loaded exit room
  have high := room.above
  obtain ⟨q,bytes,m,ran,_,_⟩ := NativeHeapGuard14.checked_extend_ready
    valid.heap fits (valid.fence.memory _ high) ready
  let t : NativeDomainOwners14.State := ⟨bytes,m⟩
  obtain ⟨who,_,registeredQ,post,other⟩ := NativeJointEdgeStore14.placed (t := t) (r := r)
    valid room bound ran
  obtain ⟨complete,reads⟩ := NativeJointEdgeStore14.kept (s := t) dst post
  obtain ⟨_,located,value,old,frame⟩ := NativeHeapGuard14.checked_extend valid.heap ran
  let final := setTarget t addr dst
  let a : NativeParserStore14.Arena := ⟨final,q :: s.arena.kept,addr+32⟩
  have freshSlot : o.slot ∉ s.arena.kept := by
    have unique := v.exact.distinct
    rw [out.keys] at unique
    exact (List.nodup_cons.mp unique).1
  have above := (out.history.footprints o.slot out.kept.tracked r reg).resolve_left
    (fun z => freshSlot z.1)
  have prior : s.arena.limit ≤ addr := out.history.forward.trans high
  have suffix (j : Nat) (inside : footprint q (fresh u.owners r.data r.capacity) j) :
      s.arena.limit ≤ j := by
    rcases inside with head | data
    · rw [who] at head
      exact prior.trans head.1
    · exact above j (.inr data)
  have extension : Carries s.arena a := by
    refine ⟨complete,prior.trans (Nat.le_add_right _ _),?_,fun _ mem =>
      List.mem_cons_of_mem _ mem,?_⟩
    · intro j low
      have far := NativeJointEdgeStore14.away t addr dst (j := j) (.inl (by omega))
      exact far.trans ((frame j (fun hit => (suffix j hit).not_gt low)).trans (carry.bytes j low))
    · intro w mem z known
      rcases List.mem_cons.mp mem with eq | before
      · subst w
        cases Option.some.inj (registeredQ.symm.trans known)
        exact .inr suffix
      · exact carry.footprints w before z ((old w before).1.symm.trans known)
  have oldMem := previous.resident
  have off : x.place.address ≠ addr := by
    obtain ⟨f,_,found,_⟩ := valid.heap.live x.place oldMem
    have lim := (valid.fence.bounds x.place oldMem f found).1
    omega
  have retained : Label a x rows := by
    refine ⟨List.mem_cons_of_mem _ oldMem,previous.owner.frame (other _ off),?_,
      previous.normalized⟩
    apply (reads _ (List.mem_cons_of_mem _ oldMem)).trans
    rw [NativeDomainOwners14.State.read_words]
    have before : u.read x.place = some rows := previous.value
    rw [NativeDomainOwners14.State.read_words] at before
    exact (congrArg (Option.map (List.map MirNormalization14.project))
      (old x.place oldMem).2).trans before
  have same : t.read q = some rows := by
    have source := out.kept.cloned
    rw [NativeDomainOwners14.State.read_words] at source ⊢
    simp only [NativeNormalize14.read,reg,Option.bind_some,loaded] at source
    rw [show NativeNormalize14.read t.bytes t.owners q = some words from value]
    exact source
  have moved : o.call.callee 3 = some (.index dst) := by rw [out.clone.frame]; rfl
  have branch : o.branch = 2 := by rw [out.switch]; cases rows <;> simp_all only [ne_eq,List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,not_true_eq_false]
  refine ⟨⟨withArena s a,q⟩,?_,reattach h (NativeJointHeap14.extend h.shared extension),
    retained,⟨congrArg NativeLoan14.Place.address who,List.mem_cons_self,
      ⟨_,located,rfl⟩,(reads q List.mem_cons_self).trans same,previous.normalized,
      NativeJointEdgeStore14.word (s := t) width⟩,rfl,extension,rfl,rfl,?_,
      ⟨r,_,reg,registeredQ,rfl,rfl,(congrArg NativeLoan14.Place.id who).trans counter⟩⟩
  · change dst < 18446744073709551616 at width
    simp [materialize,branch,moved,width,reg,loaded,exit,ran,a,final,t]
  · exact gone.later (NativeCensus14.checked_exact valid.exact ran).2

end RegexRel.SourceMatch.Trust.NativeJointEdge14
