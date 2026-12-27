module

public import RegexRel.SourceMatch.Trust.NativeArenaSlots14
public import RegexRel.SourceMatch.Trust.NativeGrow14

/-! A concrete allocation plan for the two-source arena and an empty Vec.
Growth reserves disjoint contiguous blocks beyond the initial arena.
The number of pushes is bounded before entering a byte-backed loop, and
any smaller number uses the same plan without consuming unused responses. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeGrowthPlan14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeArena14 (Space l r d)
open NativeArenaSlots14 (first second result)
open NativeBinary14 (separate disjoint)
open NativeDomain14 (Slot apart fetch)
open NativeGrow14 (Allocation State PlanReady growthCapacity)

def endOfArena (s : Space) : Nat :=
  80+8*(s.left+s.right+s.result)

def Budget (s : Space) (upper : Nat) : Prop :=
  endOfArena s + 32*(upper+1) < 2^63

instance (s : Space) (upper : Nat) : Decidable (Budget s upper) := by
  unfold Budget
  infer_instance

theorem fits_of_budget {s upper} (budget : Budget s upper) : s.fits := by
  apply NativeArena14.fits_of_budget
  unfold Budget endOfArena at budget
  omega

/-- Reserve only actual growth responses. A block is allocated exactly at
the end of the previous one, starting after the initial arena. -/
def reservations (upper addr capacity : Nat) : List Allocation :=
  if capacity < upper then
    let next := growthCapacity capacity
    ⟨addr,next⟩ :: reservations upper (addr+8*next) next
  else []
termination_by upper-capacity
decreasing_by
  have larger := NativeGrow14.growthCapacity_room capacity
  omega

theorem reservations_order (upper addr capacity : Nat) :
    (∀ a ∈ reservations upper addr capacity, addr ≤ a.data) ∧
      (reservations upper addr capacity).Pairwise Allocation.apart := by
  rw [reservations]
  by_cases room : capacity < upper
  · rw [ite_eq_left room]
    let next := growthCapacity capacity
    have larger := NativeGrow14.growthCapacity_room capacity
    obtain ⟨floor,pair⟩ := reservations_order upper (addr+8*next) next
    change (∀ a ∈ (⟨addr,next⟩ :: reservations upper (addr+8*next) next), addr ≤ a.data) ∧ _
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,pair⟩⟩
    · intro a member
      rcases List.mem_cons.mp member with same | tail
      · cases same
        exact Nat.le_refl _
      · exact (Nat.le_add_right _ _).trans (floor a tail)
    · intro a tail
      unfold Allocation.apart disjoint
      exact Or.inr (Or.inr (Or.inl (floor a tail)))
  · simp [room]
termination_by upper-capacity
decreasing_by
  omega

def state (s : Space) (mem : Heap) (upper : Nat) : State :=
  ⟨mem,result s,reservations upper (endOfArena s) s.result⟩

/-- The next reservation follows the current payload. Doubling leaves
enough credit that all reservations made so far, including the next one,
occupy at most twice the capacity of the newest block. -/
private structure Next (s : Space) (slot : Slot) (addr : Nat) : Prop where
  header : slot.place.header = d.header
  owner : slot.region.owner = s.output.owner
  payload : endOfArena s ≤ slot.region.data
  available : slot.region.data+8*slot.region.capacity ≤ addr
  aligned : addr % 8 = 0
  credit : addr ≤ endOfArena s + 16*slot.region.capacity

private theorem currentApart {s slot addr} (layout : Next s slot addr) :
    NativeGrow14.allApart [first s,second s] slot = true := by
  have floor := layout.payload
  unfold endOfArena at floor
  rw [NativeGrow14.allApart_iff]
  intro operand member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;>
    simp [apart,first,second,separate,disjoint,l,r,d,Space.first,Space.second,Space.output,
      layout.header,layout.owner] <;> omega

private theorem next_request {s upper slot addr} (budget : Budget s upper)
    (layout : Next s slot addr) (needed : slot.region.capacity < upper) :
    let req : Allocation := ⟨addr,growthCapacity slot.region.capacity⟩
    NativeGrow14.Growth slot req ∧
      Next s (NativeGrow14.moved slot req) (addr+8*req.capacity) := by
  let next := growthCapacity slot.region.capacity
  have bigger : slot.region.capacity < next := NativeGrow14.growthCapacity_room _
  have twice : 2*slot.region.capacity ≤ next := Nat.le_max_right _ _
  have small : next ≤ 2*(upper+1) := by
    change max 4 (2*slot.region.capacity) ≤ 2*(upper+1)
    exact max_le (by omega) (by omega)
  have credit : addr+8*next ≤ endOfArena s + 16*next := by
    have := layout.credit
    omega
  have limit : addr+8*next < 2^63 := by
    unfold Budget at budget
    omega
  have floor := layout.payload
  have old := layout.available
  have nonzero : 0 < addr := by unfold endOfArena at floor; omega
  have alignment : addr % 4 = 0 := by have := layout.aligned; omega
  have payload : endOfArena s ≤ addr := by omega
  have afterHeader : slot.place.header+24 ≤ addr := by
    rw [layout.header]
    unfold endOfArena at floor
    change 56+24 ≤ addr
    omega
  change NativeGrow14.Growth slot ⟨addr,next⟩ ∧
    Next s (NativeGrow14.moved slot ⟨addr,next⟩) (addr+8*next)
  refine ⟨⟨rfl,?_,?_,?_⟩,?_⟩
  · change slot.region.capacity+1 ≤ next ∧ 0 < addr ∧ addr % 4 = 0 ∧
      8*next < 2^63 ∧ addr < 2^64 ∧ addr+8*next ≤ 2^64
    exact ⟨by omega,nonzero,alignment,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inr (Or.inl afterHeader))
  · exact Or.inr (Or.inr (Or.inl old))
  · exact ⟨layout.header,layout.owner,payload,Nat.le_refl _,by have := layout.aligned; omega,credit⟩

private theorem planned {s upper slot addr len count} (budget : Budget s upper)
    (layout : Next s slot addr) (lenFits : len ≤ slot.region.capacity) (enough : len+count ≤ upper) :
    (NativeGrow14.schedule [first s,second s] slot (reservations upper addr slot.region.capacity)
      len count).isSome = true := by
  induction count generalizing slot addr len with
  | zero => rfl
  | succ rest ih =>
    have apartNow := currentApart layout
    by_cases spare : len < slot.region.capacity
    · have scheduled : NativeGrow14.planStep [first s,second s] slot
          (reservations upper addr slot.region.capacity) len =
          some (slot,reservations upper addr slot.region.capacity) := by
        simp [NativeGrow14.planStep,apartNow,spare]
      simpa only [NativeGrow14.schedule,scheduled,Bind.bind,Option.bind_some] using
        ih layout (show len+1 ≤ slot.region.capacity by omega) (show len+1+rest ≤ upper by omega)
    · have filled : len = slot.region.capacity := by omega
      have needed : slot.region.capacity < upper := by omega
      let next := growthCapacity slot.region.capacity
      let req : Allocation := ⟨addr,next⟩
      obtain ⟨growth,layout'⟩ := next_request budget layout needed
      change NativeGrow14.Growth slot req at growth
      change Next s (NativeGrow14.moved slot req) (addr+8*next) at layout'
      have plan : reservations upper addr slot.region.capacity =
          req :: reservations upper (addr+8*next) next := by
        rw [reservations,ite_eq_left needed]
      have scheduled : NativeGrow14.planStep [first s,second s] slot
          (reservations upper addr slot.region.capacity) len =
          some (NativeGrow14.moved slot req,reservations upper (addr+8*next) next) := by
        simp [NativeGrow14.planStep,apartNow,filled,plan,growth,currentApart layout']
      have grow := NativeGrow14.growthCapacity_room slot.region.capacity
      have room : len+1 ≤ (NativeGrow14.moved slot req).region.capacity := by
        change len+1 ≤ growthCapacity slot.region.capacity
        omega
      have newCapacity : (NativeGrow14.moved slot req).region.capacity = next := rfl
      simpa only [NativeGrow14.schedule,scheduled,Bind.bind,Option.bind_some,newCapacity] using
        ih layout' room (show len+1+rest ≤ upper by omega)

theorem planReady {s mem upper count} (zero : s.result = 0) (budget : Budget s upper)
    (blankAfter : ∀ q, endOfArena s ≤ q → mem q = none) (le : count ≤ upper) :
    PlanReady [first s,second s] (state s mem upper) 0 count := by
  obtain ⟨floor,pair⟩ := reservations_order upper (endOfArena s) s.result
  have addr : (result s).region.data = endOfArena s := by
    simp [result,Space.output,endOfArena,zero]
  have cap : (result s).region.capacity = s.result := rfl
  have header : (result s).place.header = 56 := rfl
  have start : Next s (result s) (endOfArena s) := by
    refine ⟨rfl,rfl,by rw [addr],?_,?_,by omega⟩
    · rw [addr,cap,zero]
      omega
    · unfold endOfArena
      omega
  refine ⟨⟨?_,pair⟩,planned budget start (Nat.zero_le _) (by simpa using le)⟩
  intro a member
  have bound := floor a member
  refine ⟨?_,?_,?_⟩
  · rw [VecPayload14.vacant_iff]
    intro j _
    apply blankAfter
    omega
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    change (result s).place.header+24 ≤ a.data
    rw [header]
    unfold endOfArena at bound
    omega
  · apply Or.inl
    change 8*(result s).region.capacity = 0
    rw [cap,zero]

private theorem init_tail {s xs ys mem} (ran : NativeArena14.init s xs ys = some mem)
    (q : Nat) (after : endOfArena s ≤ q) : mem q = none := by
  unfold NativeArena14.init at ran
  split at ran
  · obtain ⟨mid,firstWrite,lastWrite⟩ := Option.bind_eq_some_iff.mp ran
    have left := (NativeSet14.read_spec (NativeSet14.published firstWrite)).2.2.1.1
    have right := (NativeSet14.read_spec (NativeSet14.published lastWrite)).2.2.1.1
    change xs.length ≤ s.left at left
    change ys.length ≤ s.right at right
    unfold endOfArena at after
    rw [NativeSet14.frame lastWrite q
      (Or.inr (show 32+24 ≤ q by omega))
      (Or.inr (show 80+8*s.left+8*ys.length ≤ q by omega))]
    rw [NativeSet14.frame firstWrite q
      (Or.inr (show 8+24 ≤ q by omega))
      (Or.inr (show 80+8*xs.length ≤ q by omega))]
    rfl
  · contradiction

/-- Install the empty destination and reserve a plan after both source
allocations, checking the single arena budget before any initialization. -/
def prepare (s : Space) (xs ys : List WordInterval) (upper : Nat) : Option State := do
  if s.result = 0 ∧ Budget s upper then
    let mem ← NativeArena14.init s xs ys
    let empty ← NativeSet14.publish mem s.output d []
    return state s empty upper
  else none

theorem prepare_exact {s xs ys upper}
    (zero : s.result = 0) (leftFit : xs.length ≤ s.left) (rightFit : ys.length ≤ s.right)
    (budget : Budget s upper) :
    ∃ start, prepare s xs ys upper = some start ∧ start.slot = result s ∧
      fetch start.bytes (first s) = some xs ∧ fetch start.bytes (second s) = some ys ∧
      fetch start.bytes start.slot = some [] ∧
      ∀ n ≤ upper, PlanReady [first s,second s] start 0 n := by
  obtain ⟨mem,prepared,left,right,reserve⟩ :=
    NativeArena14.init_exact ⟨fits_of_budget budget,leftFit,rightFit⟩
  have ready : NativeSet14.Ready mem s.output d ([] : List WordInterval).length := by
    simpa only [zero,List.length_nil] using reserve
  let empty := NativeSet14.install mem s.output d []
  have written : NativeSet14.publish mem s.output d [] = some empty :=
    NativeSet14.publish_exact ready
  have tail : ∀ q, endOfArena s ≤ q → empty q = none := by
    intro q after
    rw [NativeSet14.frame written q]
    · exact init_tail prepared q after
    · exact Or.inr (show 56+24 ≤ q by unfold endOfArena at after; omega)
    · right
      simpa only [Space.output,List.length_nil,Nat.mul_zero,Nat.add_zero,endOfArena,zero] using after
  obtain ⟨_,ld,rd⟩ := NativeArena14.order s
  exact ⟨state s empty upper,by simp [prepare,zero,budget,prepared,written],rfl,
    NativeArena14.kept ld left written,NativeArena14.kept rd right written,
    NativeSet14.published written,fun _ hn => planReady zero budget tail hn⟩

theorem prepare_refused {s xs ys upper}
    (bad : s.result ≠ 0 ∨ ¬ Budget s upper) : prepare s xs ys upper = none := by
  rcases bad with nonzero | exceeds
  · simp [prepare,nonzero]
  · simp [prepare,exceeds]

end RegexRel.SourceMatch.Trust.NativeGrowthPlan14
