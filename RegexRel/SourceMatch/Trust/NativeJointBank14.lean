module

public import RegexRel.SourceMatch.Trust.NativeJointPrefix14
public import RegexRel.SourceMatch.Trust.NativeCoexistGrowth14

/-! A complete byte frame through the empty result, paid growth and the
two operand retirements. The incoming registry may contain older sets. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointBank14

open NativeJointPrefix14 (High)
open NativeCoexist14 (Keeps)
open NativeDomainOwners14 (State Returned)
open NativeDotGrowth14 (Prepared)
open NativeDotCaller14 (single dest bound)
open NativeSuffix14 (Fence header data nextIndex endAddress nextIndex_above)
open NativeHeapGuard14 (Valid)
open NativeLoan14 (Place)
open NativeNormalize14 (registered clear footprint)

structure Ready (s : State) (kept : List Place) (lo : Nat) (mode : Alphabet)
    (p : Prepared) : Prop where
  trace : ∃ before, NativeDotPlan14.Admitted before kept mode (dest lo mode) p
  bytes : Keeps lo s.bytes p.growth.bytes
  high : High lo p.memory
  left : lo ≤ p.leftLoan.place.address
  right : lo ≤ p.rightLoan.place.address
  head : lo ≤ p.result.address

theorem mark (lo : Nat) (mode : Alphabet) :
    lo ≤ header (single lo mode) ∧ lo ≤ header (dest lo mode) := by
  have one := nextIndex_above lo
  have two := nextIndex_above (NativeDotDomain14.mark mode (nextIndex lo))
  change NativeDotDomain14.mark mode (nextIndex lo) ≤ header (single lo mode) at two
  rw [NativeDotDomain14.mark_eq] at two
  have three := nextIndex_above (endAddress (single lo mode) 1)
  change data (single lo mode) + 8 * 1 ≤ header (dest lo mode) at three
  unfold data at three
  omega

variable {s : State} {kept : List Place} {lo : Nat} {mode : Alphabet} {p : Prepared}

theorem prepare (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept lo)
    (space : bound lo mode < 2^63) (ran : NativeDotCaller14.prepare s kept lo mode = some p) :
    Ready s kept lo mode p := by
  obtain ⟨domainSpace,newlineSpace⟩ := NativeDotCaller14.room space
  obtain ⟨made,d,built,dom⟩ := NativeDotDomain14.succeeds (s := s) valid fence
    (nextIndex_above _) (NativeSuffix14.nextIndex_positive _) domainSpace
  obtain ⟨scratch,source,stages⟩ := NativeAlphabetCost14.staged built
  obtain ⟨first,high⟩ := NativeJointPrefix14.staged (NativeJointPrefix14.initial fence)
    (nextIndex_above _) stages
  obtain ⟨ready,args,l,r,entered,both⟩ :=
    NativeDotOperands14.succeeds built dom.heap dom.fence dom.owned
      (NativeDotSkip14.not_mem valid dom) (by rw [dom.counter]; omega) newlineSpace
  obtain ⟨_,_,edges⟩ := NativePlacementPay14.singleton_steps built entered
  obtain ⟨singleAbove,head⟩ := mark lo mode
  have highReady := NativeJointPrefix14.singleton high singleAbove edges
  have second : Keeps lo made.bytes ready.bytes := fun j hj => both.bytes j (hj.trans_le singleAbove)
  obtain ⟨actual,done,plan,left,right⟩ :=
    NativeDotPlan14.enter valid.registry entered both.heap both.fence
      (nextIndex_above _) (NativeSuffix14.nextIndex_positive _) space
  have eq : actual = p := Option.some.inj (done.symm.trans ran)
  subst actual
  have third : Keeps lo ready.bytes p.growth.bytes := by
    intro j below
    apply plan.ready.callerBytes
    unfold footprint
    rw [plan.location,plan.capacity]
    unfold dest at head
    omega
  have final : High lo p.memory := by
    have allocated := (NativeHeapGuard14.checked_allocatePublish_spec plan.allocated).2
    obtain ⟨⟨_,_⟩,alloc,rest⟩ := Option.bind_eq_some_iff.mp allocated
    obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
    cases pair
    exact NativeJointPrefix14.allocated highReady (fun h => False.elim ((Nat.lt_irrefl 0) h)) alloc
  refine ⟨⟨ready,plan⟩,first.trans (second.trans third),final,?_,?_,?_⟩
  · rw [left,both.leftPlace,dom.place]
    change lo ≤ header (NativeDotDomain14.destIndex mode (nextIndex lo))
    rw [NativeDotDomain14.consecutive]
    have := nextIndex_above lo
    unfold endAddress data
    omega
  · rw [right,both.rightAddress]
    exact singleAbove
  · rw [plan.location]
    exact head

/-- Empty Vecs may use a dangling address. No byte is exposed at that
address. The first relocation must consume a member of the admitted bank. -/
theorem floor {lo operands s xs out}
    (ran : NativeGrow14.fold operands s xs = some out)
    (initial : 0 < s.slot.region.capacity → lo ≤ s.slot.region.data)
    (bank : ∀ a ∈ s.plan, lo ≤ a.data) :
    ∀ (_positive : 0 < out.slot.region.capacity), lo ≤ out.slot.region.data := by
  induction xs generalizing s with
  | nil => cases ran; exact initial
  | cons x xs ih =>
    obtain ⟨mid,pushed,rest⟩ := Option.bind_eq_some_iff.mp ran
    apply ih rest _ (fun a mem => bank a (NativeGrow14.push_plan_subset pushed a mem))
    obtain ⟨words,read⟩ := NativeGrow14.push_loaded pushed
    cases NativeGrow14.push_cases read pushed with
    | spare => exact initial
    | grow a tail _ _ response _ _ _ => exact fun _ => bank a (by simp [response])

theorem result (h : Ready s kept lo mode p) {out : Returned}
    (effect : NativeDotReturn14.Effect p 32 out) :
    Keeps lo s.bytes out.state.bytes ∧
    ∀ r, registered out.state.owners out.result = some r →
      lo ≤ out.result.address ∧ (0 < r.capacity → lo ≤ r.data) := by
  obtain ⟨before,plan⟩ := h.trace
  have paid := (NativeDotPrice14.threshold plan 32).mpr (Nat.le_refl _)
  have folded : NativeGrow14.fold p.operands p.growth p.emitted = some (p.pay 32).state :=
    NativePaidGrowth14.fold_success paid
  have bank : ∀ a ∈ p.growth.plan, lo ≤ a.data := by
    intro a mem
    rw [plan.bank] at mem
    have above := NativeGrowSuffix14.plan_floor mem
    have head := (mark lo mode).2
    unfold data at above
    omega
  constructor
  · intro j below
    have head : NativeGrow14.Outside p.growth.slot.place.header 24 j := by
      rw [plan.ready.outputLocation]
      exact .inl (below.trans_le h.head)
    have body : NativeGrow14.Outside p.growth.slot.region.data (8*p.growth.slot.region.capacity) j := by
      unfold NativeGrow14.Outside
      rw [plan.capacity]
      omega
    have unchanged := NativeGrow14.fold_frame folded j head body
      (fun a mem => .inl (below.trans_le (bank a mem)))
    have outsideL := h.high.outside h.left (NativeCoexistGrowth14.receiver_region plan.ready.leftResolved) below
    have outsideR := h.high.outside h.right (NativeCoexistGrowth14.receiver_region plan.ready.rightResolved) below
    rw [effect.bytes]
    simpa only [clear,ite_eq_right outsideL,ite_eq_right outsideR] using
      (show (p.pay 32).state.bytes j = s.bytes j from unchanged.trans (h.bytes j below))
  · intro r reg
    cases Option.some.inj (effect.region.symm.trans reg)
    refine ⟨by rw [effect.result]; exact h.head, floor folded ?_ bank⟩
    rw [plan.capacity]
    omega

end RegexRel.SourceMatch.Trust.NativeJointBank14
