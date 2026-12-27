module

public import RegexRel.SourceMatch.Trust.NativeClassLocals14

/-! The loop boundary carries the same stack, heap and registry. Obtain the
two source records by reading the tracked owners in this state. In particular
neither an arbitrary pair of lists nor a fresh parser instance is required. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassEntry14

open NativeClassUpdate14
open NativeClassLocals14 (Idle install)
open NativeFrame14 (Stack Region)
open NativeSetCall14 (Value)
open NativeLoan14 (Place locate)
open NativeNormalize14 (Memory registered read view)
open NativeHeapGuard14 (Valid)
open NativeClassGuard14 (Guarded Tracking checkedRun)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)

def Owned (m : Memory) (p : Place) : Prop :=
  ∃ a, locate m p.address p = some a ∧ a.stack = []

structure Loop (cap : Nat) (f : Region) (s : Stack Value) (bytes : Heap)
    (m : Memory) (p : Place) (kept : List Place) : Prop where
  heap : Valid bytes m (p :: kept)
  distinct : p ∉ kept
  owner : Owned m p
  idle : Idle cap f s m p

variable {cap : Nat} {f : Region} {s : Stack Value} {bytes : Heap}
  {m : Memory} {p q : Place} {kept : List Place} {k : Kind} {c : Candidate}
  {out : Result} {pool : List Candidate}

theorem Owned.frame {after : Memory} (own : Owned m p)
    (same : after.atAddress p.address = m.atAddress p.address) : Owned after p := by
  obtain ⟨a,found,free⟩ := own
  exact ⟨a,by simpa only [locate,same] using found,free⟩

theorem restrict {xs ys : List Place} (heap : Valid bytes m xs)
    (sub : ∀ p, ∀ (_mem : p ∈ ys), p ∈ xs) : Valid bytes m ys :=
  ⟨heap.registry,fun p h => heap.live p (sub p h),
    fun p h q l => heap.separated p (sub p h) q (sub q l)⟩

theorem Loop.frame {after : Memory} {next : Heap} (loop : Loop cap f s bytes m p kept)
    (heap : Valid next after (q :: p :: kept)) (new : q ∉ p :: kept)
    (same : after.atAddress p.address = m.atAddress p.address)
    (future : NativeHistory14.Future m after) : Loop cap f s next after p (q :: kept) :=
  ⟨restrict heap (by simp [or_left_comm]),by simp_all [loop.distinct,Ne.symm],
    loop.owner.frame same,loop.idle.later future⟩

/-- Both locations were obtained from the caller. Exact place equalities
keep the allocation identities and epochs available to the continuation. -/
theorem derive (loop : Loop cap f s bytes m p (q :: kept)) (item : Owned m q)
    (fresh : q ∉ kept) (k : Kind) :
    ∃ i : Initial k cap f (install k f s q) bytes m,
      i.old = p ∧ i.item = q ∧ Tracking i kept := by
  obtain ⟨r,xs,rp,rx⟩ := loop.heap.live p (by simp)
  obtain ⟨t,ys,tq,ty⟩ := loop.heap.live q (by simp)
  obtain ⟨a,la,freeA⟩ := loop.owner
  obtain ⟨b,lb,freeB⟩ := item
  obtain ⟨ap,pa⟩ := NativeLoan14.locate_sound la
  obtain ⟨bq,qb⟩ := NativeLoan14.locate_sound lb
  obtain ⟨frame,oldLocal,itemLocal⟩ := NativeClassLocals14.install_ready loop.idle k q
  have d := loop.distinct
  simp only [List.mem_cons, not_or] at d
  obtain ⟨ne,rest⟩ := d
  have sep := loop.heap.separated p (by simp) q (by simp) ne r t rp tq
  have rid : r.owner = p.id := (NativeSet14.read_spec rx).1.2.1
  have tid : t.owner = q.id := (NativeSet14.read_spec ty).1.2.1
  have distinct : r.owner ≠ t.owner := by rw [rid,tid]; exact sep.1
  have ar : a.payload = some r := by simpa [registered,la] using rp
  have bt : b.payload = some t := by simpa [registered,lb] using tq
  let i : Initial k cap f (install k f s q) bytes m :=
    ⟨p.address,q.address,a,b,r,t,xs,ys,frame,by rw [pa]; exact oldLocal,
      by rw [qb]; exact itemLocal,ap,bq,freeA,freeB,ar,bt,
      by rw [pa,qb]; exact ⟨distinct,sep.2⟩,by rw [pa]; exact rx,by rw [qb]; exact ty⟩
  have ip : i.old = p := pa
  have iq : i.item = q := qb
  refine ⟨i,ip,iq,⟨by rw [ip,iq]; exact loop.heap,?_⟩⟩
  intro x mem
  rw [ip,iq]
  exact ⟨fun e => rest (e ▸ mem),fun e => fresh (e ▸ mem)⟩

theorem initial_reads {i : Initial k cap f s bytes m} :
    read bytes m i.old = some i.leftWords ∧ read bytes m i.item = some i.rightWords := by
  have l : registered m i.old = some i.oldRegion := by
    simp [registered,locate,Initial.old,NativeLoan14.place,i.oldFound,i.oldPayload]
  have r : registered m i.item = some i.itemRegion := by
    simp [registered,locate,Initial.item,NativeLoan14.place,i.itemFound,i.itemPayload]
  simp only [NativeNormalize14.read,l,r,Option.bind_some]
  exact ⟨i.oldBytes,i.itemBytes⟩

variable {im : Input raw manifest}

theorem resume (loop : Loop cap f s bytes m p (q :: kept))
    {i : Initial k cap f (install k f s q) bytes m}
    (effect : Effect im i c out) (guarded : Guarded bytes m kept c out) :
    Loop cap f out.stack out.bytes out.memory out.owner kept := by
  refine ⟨guarded.heap,guarded.ownerNotSurvivor,?_,
    NativeClassLocals14.again loop.idle k loop.heap.registry effect⟩
  rw [effect.owner]
  exact ⟨⟨m.nextId,0,0,some (c.slot m.nextId).region,[]⟩,by simp [locate,guarded.destination,NativeLoan14.place],rfl⟩

end RegexRel.SourceMatch.Trust.NativeClassEntry14
