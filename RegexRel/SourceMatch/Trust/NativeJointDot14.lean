module

public import RegexRel.SourceMatch.Trust.NativeJointBank14
public import RegexRel.SourceMatch.Trust.NativePaidDotRoute14

/-! Reuse every byte preceding the set vector frontier. This includes
the current receiver and any saved concatenation payload. Only the
returned set's own header and live payload need lie in the new suffix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointDot14

open NativeCoexist14 (Keeps)
open NativeDomainOwners14 (State Returned)
open NativePlacementPay14 (Checkpoint run domainCost copyRequest domainRequest)
open NativePlacementPayMeter14 (Request Stop Receipt)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence nextIndex nextIndex_above header data)
open NativeDotDomain14 (capacity destIndex)
open NativeNormalize14 (registered)
open NativeLoan14 (Place)
open MirIntervalBytes14 (Heap)

def checkpoint : Checkpoint → State
  | .entry s | .copied s _ | .domain s _ | .borrowed s _ _ | .operands s _ _ _ => s
  | .growth p => ⟨p.growth.bytes,p.memory⟩

def Protected (lo : Nat) (old : Heap) (r : Receipt Checkpoint Returned) : Prop :=
  match r.outcome with
  | .ok ret => Keeps lo old ret.state.bytes ∧
    ∀ region, registered ret.state.owners ret.result = some region →
      lo ≤ ret.result.address ∧ (0 < region.capacity → lo ≤ region.data)
  | .error (.denied cut ask) => Keeps lo old (checkpoint cut).bytes ∧ r.remaining < ask.bytes
  | .error _ => False

variable {s : State} {kept : List Place} {limit : Nat} {mode : Alphabet} {skip : Bool}
  {funds : Nat}

theorem all (im : NativeDotReturn14.Image raw manifest) (valid : Valid s.bytes s.owners kept)
    (fence : Fence s.bytes s.owners kept limit)
    (space : NativeAtomDot14.frontier limit mode skip < 2^63) (funds : Nat) :
    Protected limit s.bytes (run s kept limit mode skip funds) := by
  have above := nextIndex_above limit
  have high := NativeJointPrefix14.initial fence
  have room : NativeDotDomain14.mark mode (nextIndex limit) ≤ 2^64 := by
    cases skip
    · exact (NativeDotCaller14.room space).1
    · exact (Nat.le_of_lt space).trans (by decide)
  obtain ⟨made,d,built,_⟩ := NativeDotDomain14.succeeds (s := s) valid fence
    above (NativeSuffix14.nextIndex_positive _) room
  obtain ⟨scratch,source,staged⟩ := NativeAlphabetCost14.staged built
  by_cases first : (copyRequest s mode (nextIndex limit)).bytes ≤ funds
  · by_cases domain : domainCost mode ≤ funds
    · cases skip with
      | true =>
        obtain ⟨_,_,out,construction,receipt,ran⟩ :=
          NativePlacementPay14.true_return valid fence room domain
        rw [ran]
        refine ⟨(NativeJointPrefix14.staged high above construction).1,?_⟩
        intro r reg
        cases Option.some.inj (receipt.domain.region.symm.trans reg)
        rw [receipt.domain.place]
        have head : limit ≤ header (destIndex mode (nextIndex limit)) := by
          rw [NativeDotDomain14.consecutive]
          unfold NativeSuffix14.endAddress data
          omega
        exact ⟨head,fun _ => head.trans (by change header _ ≤ data _; unfold data; omega)⟩
      | false =>
        have bound : NativeDotCaller14.bound limit mode < 2^63 := space
        obtain ⟨steps,derived⟩ := NativePlacementPay14.derive valid fence bound
        by_cases single : domainCost mode + 8 ≤ funds
        · obtain ⟨_,pre⟩ := derived.caller
          have safe := NativeJointBank14.prepare valid fence bound pre.entered
          by_cases last : domainCost mode + 40 ≤ funds
          · obtain ⟨out,ran,_,effect⟩ := NativePlacementPay14.false_return derived im last
            rw [ran]
            exact NativeJointBank14.result safe effect
          · have short : funds - domainCost mode - 8 < 32 := by omega
            rw [(NativePlacementPay14.run_growth_denied derived single short).1]
            refine ⟨safe.bytes,?_⟩
            change funds - domainCost mode - 8 < (steps.lastRequest limit mode).bytes
            exact short
        · have short : funds - domainCost mode < 8 := by omega
          rw [NativePlacementPay14.run_singleton_denied derived domain short]
          have frame := (NativeJointPrefix14.staged high above derived.staged).1
          have bytes := (NativeDomainOwners14.borrowLocalFrom_spec derived.edges.loan).2.2.2
          exact ⟨by change Keeps limit s.bytes steps.borrowed.bytes; rw [bytes]; exact frame,short⟩
    · have short : funds - (copyRequest s mode (nextIndex limit)).bytes <
          (domainRequest scratch mode (nextIndex limit) (capacity mode)).bytes := by
        change funds - 8 * capacity mode < 8 * capacity mode
        change 8 * capacity mode ≤ funds at first
        unfold domainCost at domain
        omega
      rw [NativePlacementPay14.run_reserve_denied staged.copied staged.measured first short]
      exact ⟨(NativeJointPrefix14.copied high above staged.copied).1,short⟩
  · have short := Nat.lt_of_not_ge first
    rw [NativePlacementPay14.run_copy_denied short]
    exact ⟨Keeps.rfl _ _,short⟩

theorem returned {paid : List Request} {left : Nat} {ret : Returned}
    (im : NativeDotReturn14.Image raw manifest)
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : NativeAtomDot14.frontier limit mode skip < 2^63)
    (ran : run s kept limit mode skip funds = ⟨paid,left,.ok ret⟩) :
    Keeps limit s.bytes ret.state.bytes ∧
      ∀ r, registered ret.state.owners ret.result = some r →
        limit ≤ ret.result.address ∧ (0 < r.capacity → limit ≤ r.data) := by
  have ok := all im valid fence space funds
  rw [ran] at ok
  exact ok

theorem denied {paid : List Request} {left : Nat} {cut : Checkpoint} {request : Request}
    (im : NativeDotReturn14.Image raw manifest)
    (valid : Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (space : NativeAtomDot14.frontier limit mode skip < 2^63)
    (ran : run s kept limit mode skip funds = ⟨paid,left,.error (.denied cut request)⟩) :
    Keeps limit s.bytes (checkpoint cut).bytes ∧ left < request.bytes := by
  have ok := all im valid fence space funds
  rw [ran] at ok
  exact ok

end RegexRel.SourceMatch.Trust.NativeJointDot14
