module

public import RegexRel.SourceMatch.Trust.NativeJointRetire14

/-! Rebind a live Vec payload to the set field of a transition.
The registry retires the temporary header and installs a fresh identity.
The staged value supplies the same payload address, capacity and words.
No second interval backing store is requested. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointMove14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place free)
open NativeNormalize14 (registered footprint clear view disjoint)
open NativeParserStore14 (Arena)
open NativeSet14 (Region)
open NativeUseClone14 (drop)
open NativeHeapGuard14 (Fits fresh checkedAllocatePublish)
open MirNormalization14 (WordInterval)

structure Space (limit address : Nat) : Prop where
  above : limit ≤ address
  positive : 0 < address
  aligned : address % 8 = 0
  endWord : address + 32 ≤ 2^64

theorem prepared {a : Arena} {p : Place} {ps : List Place} {u : State} {r : Region}
    {words : List WordInterval} {address : Nat}
    (v : a.Valid) (keys : a.kept = p :: ps) (reg : registered a.u.owners p = some r)
    (read : NativeSet14.read a.u.bytes r (view p) = some words)
    (released : drop a.u p = some u) (room : Space a.limit address) :
    NativeCensus14.Valid u.bytes u.owners ps a.limit ∧
    Fits u.owners ps address r.data r.capacity ∧
    NativeSet14.Ready u.bytes (fresh u.owners r.data r.capacity)
      (view ⟨address,u.owners.nextId,0⟩) words.length ∧ r.data + 8*r.capacity ≤ a.limit := by
  unfold drop at released
  rw [reg] at released
  obtain ⟨m,freed,eq⟩ := Option.bind_eq_some_iff.mp (show
    (free a.u.owners p.address p).bind (fun m =>
      some (⟨clear a.u.bytes p r,m⟩ : State)) = some u from released)
  cases eq
  have exactA := v.exact
  rw [keys] at exactA
  obtain ⟨post,_,_,_⟩ := NativeCensus14.clear_free v reg freed
  rw [keys,exactA.without_head] at post
  have dest := room.above
  have mem : p ∈ a.kept := by rw [keys]; simp
  have bound := (v.fence.bounds p mem r reg).2
  have legal := (NativeSet14.read_spec read).2.2.1
  have length : words.length ≤ r.capacity := legal.1
  have frame := (NativeLoan14.free_spec freed).2.2.2
  refine ⟨post,?_,⟨?_,room.positive,room.aligned,?_,legal,?_,?_⟩,bound⟩
  · intro q member t known
    have away : q.address ≠ p.address := by
      intro same
      have eq := exactA.unique (List.mem_cons_of_mem _ member) List.mem_cons_self same
      exact (List.nodup_cons.mp exactA.distinct).1 (eq ▸ member)
    have original := (NativeHeapGuard14.registered_frame (p := q) (frame _ away)).symm.trans known
    have old : q ∈ a.kept := by rw [keys]; exact List.mem_cons_of_mem _ member
    have apart := v.heap.separated p mem q old (fun e => away (congrArg Place.address e.symm))
      r t reg original
    obtain ⟨head,data⟩ := v.fence.bounds q old t original
    exact ⟨.inr (.inr (.inr (head.trans dest))),.inr (.inr (.inr (data.trans dest))),
      apart.2.2.2.1,apart.2.2.2.2⟩
  · exact ⟨rfl,rfl,rfl,.inr (.inr (bound.trans dest))⟩
  · change address+24 ≤ 2^64
    have := room.endWord
    omega
  · rw [VecPayload14.vacant_iff]
    intro j _
    exact post.fence.bytes (address+j) (by omega)
  · rw [VecPayload14.vacant_iff]
    intro j hj
    have inside : footprint p r (r.data+j) := .inr ⟨by omega,by omega⟩
    change clear a.u.bytes p r (r.data+j) = none
    simp [clear,inside]

end RegexRel.SourceMatch.Trust.NativeJointMove14
