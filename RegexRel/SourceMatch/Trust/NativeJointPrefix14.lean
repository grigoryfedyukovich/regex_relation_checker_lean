module

public import RegexRel.SourceMatch.Trust.NativeJointDomain14
public import RegexRel.SourceMatch.Trust.NativePlacementPay14
public import RegexRel.SourceMatch.Trust.NativeLiveUnion14

/-! Protect the entire pre-existing heap prefix, including storage outside
the set registry. A header allocated in the suffix can only point into
that suffix, except for an empty interval reservation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointPrefix14

open NativeCoexist14 (Keeps)
open NativeDomainOwners14 (State Storage reserve_spec)
open NativeNormalize14 (Memory registered footprint)
open NativeSuffix14 (Fence header data nextIndex)
open NativeLoan14 (Place)
open NativeDotDomain14 (capacity destIndex layout)

def High (lo : Nat) (m : Memory) : Prop :=
  ∀ p r, lo ≤ p.address → registered m p = some r → 0 < r.capacity → lo ≤ r.data

theorem initial {h m ps lo} (fence : Fence h m ps lo) : High lo m := by
  intro p r high reg
  simp [registered, NativeLoan14.locate, fence.memory p.address high] at reg

theorem High.outside {lo m p r j} (high : High lo m) (head : lo ≤ p.address)
    (reg : registered m p = some r) (below : j < lo) : ¬ footprint p r j := by
  have body := high _ _ head reg
  unfold footprint
  by_cases cap : 0 < r.capacity
  · have := body cap
    omega
  · omega

theorem allocated {lo m after address p} {r : NativeSet14.Region} (high : High lo m)
    (body : 0 < r.capacity → lo ≤ r.data)
    (alloc : NativeLoan14.allocate m address r = some (p,after)) : High lo after := by
  obtain ⟨_,id,_,_,frame⟩ := NativeLoan14.allocate_spec alloc
  intro q s above reg
  by_cases here : q.address = address
  · have installed := NativeHeapGuard14.allocate_registered alloc
    obtain ⟨a,hit,pa⟩ := NativeHeapGuard14.locate_registered installed
    obtain ⟨b,other,pb⟩ := NativeHeapGuard14.locate_registered reg
    have slot := (NativeLoan14.locate_sound hit).1
    have same := (NativeLoan14.locate_sound other).1
    have addr : p.address = address := congrArg Place.address id
    rw [addr,← here] at slot
    cases Option.some.inj (slot.symm.trans same)
    cases Option.some.inj (pa.symm.trans pb)
    exact body
  · exact high _ _ above ((NativeHeapGuard14.registered_frame (p := q) (frame _ here)).symm.trans reg)

theorem reserved {lo} {s after : State} {t : Storage} {p} (high : High lo s.owners)
    (body : lo ≤ t.data) (ran : NativeDomainOwners14.reserve s t = some (p,after)) :
    High lo after.owners := by
  unfold NativeDomainOwners14.reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨_,_⟩,alloc,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact allocated high (fun _ => body) alloc

theorem freed {lo m after address p} (high : High lo m)
    (ran : NativeLoan14.free m address p = some after) : High lo after := by
  obtain ⟨_,gone,_,frame⟩ := NativeLoan14.free_spec ran
  intro q r above reg
  by_cases here : q.address = address
  · simp [registered,NativeLoan14.locate,here,gone] at reg
  · exact high _ _ above ((NativeHeapGuard14.registered_frame (p := q) (frame _ here)).symm.trans reg)

theorem copied {lo index} {s scratch : State} {src mode} (high : High lo s.owners)
    (above : lo ≤ header index) (ran : NativeAlphabetCost14.copy s mode index = some (scratch,src)) :
    Keeps lo s.bytes scratch.bytes ∧ High lo scratch.owners ∧ lo ≤ src.address := by
  unfold NativeAlphabetCost14.copy at ran
  obtain ⟨⟨p,t⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨items,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨bytes,wrote,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have body : lo ≤ data index := by unfold data; omega
  have high' := reserved high body alloc
  obtain ⟨unchanged,id,reg,_⟩ := reserve_spec alloc
  have head : lo ≤ src.address := by rw [id]; exact above
  have keeps := NativeCoexistFrames14.publish_keeps head (high' _ _ head reg) wrote
  rw [unchanged] at keeps
  exact ⟨keeps,high',head⟩

theorem staged {lo index} {s scratch made : State} {src mode d}
    (high : High lo s.owners) (above : lo ≤ header index)
    (trace : NativeAlphabetCost14.Staged s made mode index d scratch src) :
    Keeps lo s.bytes made.bytes ∧ High lo made.owners := by
  obtain ⟨one,mid,source⟩ := copied high above trace.copied
  have ran := trace.finished
  unfold NativeAlphabetCost14.finish at ran
  obtain ⟨⟨q,t⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨bytes,m⟩,built,same⟩ := Option.bind_eq_some_iff.mp ran
  have head : lo ≤ header (destIndex mode index) := by
    rw [NativeDotDomain14.consecutive]
    unfold NativeSuffix14.endAddress data
    omega
  have body : lo ≤ data (destIndex mode index) := by unfold data; omega
  have high' := reserved mid body alloc
  have address : lo ≤ q.address := by rw [(reserve_spec alloc).2.1]; exact head
  obtain ⟨a,b,sr,dr,_,_,r1,r2,pa,pb,_,_,_,_,_,_,_,drop⟩ := NativeNormalize14.run_spec built
  have rs : registered t.owners src = some sr := by simp [registered,r1,pa]
  have rd : registered t.owners q = some dr := by simp [registered,r2,pb]
  have two : Keeps lo t.bytes bytes := fun j below =>
    (NativeNormalize14.byte_effects built rs rd).2 j
      (high'.outside source rs below) (high'.outside address rd below)
  rw [(reserve_spec alloc).1] at two
  cases same
  exact ⟨one.trans two,freed high' drop⟩

theorem borrowed {lo} {s t : State} {frame src dst next ptr} (high : High lo s.owners)
    (ran : NativeDomainOwners14.borrowLocalFrom s frame src dst = some (t,next,ptr)) :
    High lo t.owners := by
  unfold NativeDomainOwners14.borrowLocalFrom at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_⟩,issued,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  unfold High at *
  simp only [(NativeLiveUnion14.loan_view issued).2.1]
  exact high

theorem newline {lo index} {s after : State} {d p} (high : High lo s.owners)
    (above : lo ≤ header index)
    (ran : NativeDomainOwners14.makeNewline s (NativeDotOperands14.storage index) d = some (after,p)) :
    High lo after.owners := by
  unfold NativeDomainOwners14.makeNewline at ran
  split at ran
  · obtain ⟨⟨_,_⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      have low := reserved high (t := NativeDotOperands14.storage index) (show lo ≤ data index by unfold data; omega) alloc
      exact low
    · contradiction
  · contradiction

theorem singleton {lo index} {s t : State} {d frame l r b f}
    (high : High lo s.owners) (above : lo ≤ header index)
    (steps : NativePlacementPay14.SingletonSteps s d index t frame l r b f) :
    High lo t.owners := by
  obtain ⟨_,_,_,ran,_,second⟩ := steps.finish
  exact borrowed (newline (borrowed high steps.loan) above ran) second

end RegexRel.SourceMatch.Trust.NativeJointPrefix14
