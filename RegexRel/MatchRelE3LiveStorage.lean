module

public import RegexRel.MatchRelE3WorkerStorage

@[expose] public section
namespace RegexRel.MatchRelE3

/-- Store each logical slot identity once. A phase's private footprint
also accounts for any private objects retained from earlier phases. -/
structure LiveStorage (Id : Type) where
  shared : Finset Id
  setup : Finset Id
  worker : Finset Id
  validation : Finset Id
  rendering : Finset Id

variable {Id : Type} [DecidableEq Id]

def LiveStorage.peak (x : LiveStorage Id) : Nat :=
  max ((x.shared ∪ x.setup).card) <|
    max ((x.shared ∪ x.worker).card) <|
      max ((x.shared ∪ x.validation).card) ((x.shared ∪ x.rendering).card)

/-- The peak combines the shared slot set with the maximum of the
additional phase storage. A shared slot also named by a phase is
removed from that phase's additional count. -/
theorem LiveStorage.peak_exact (x : LiveStorage Id) :
    x.peak = x.shared.card +
      max (x.setup \ x.shared).card
        (max (x.worker \ x.shared).card
          (max (x.validation \ x.shared).card (x.rendering \ x.shared).card)) := by
  have split (allocated : Finset Id) :
      (x.shared ∪ allocated).card = x.shared.card + (allocated \ x.shared).card := by
    rw [Finset.union_comm, ← Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right
      (s₁ := allocated) (s₂ := x.shared)), Finset.union_sdiff_right, Nat.add_comm]
  unfold LiveStorage.peak
  simp only [split, Nat.add_max_add_left]

theorem LiveStorage.peak_bound (x : LiveStorage Id) {shared setup worker validation rendering : Nat}
    (sharedFit : x.shared.card ≤ shared)
    (setupFit : (x.setup \ x.shared).card ≤ setup)
    (workerFit : (x.worker \ x.shared).card ≤ worker)
    (validationFit : (x.validation \ x.shared).card ≤ validation)
    (renderingFit : (x.rendering \ x.shared).card ≤ rendering) :
    x.peak ≤ shared + max setup (max worker (max validation rendering)) := by
  rw [x.peak_exact]
  exact Nat.add_le_add sharedFit
    (max_le_max setupFit (max_le_max workerFit (max_le_max validationFit renderingFit)))

/-- Logical storage annotations and stack requirements are independent
inputs. Unit-slot accounting makes no assertion about allocator success
or the physical size of any representation. -/
structure PhysicalRoom where
  logicalSlots : Nat
  stackFrames : Nat

def PhysicalRoom.Fits (room : PhysicalRoom) (x : LiveStorage Id) (stackDepth : Nat) : Prop :=
  x.peak ≤ room.logicalSlots ∧ stackDepth ≤ room.stackFrames

open RustResidualMatch
open MatchSource (Samples limits)

theorem residual_worker_slots {K : Type} [DecidableEq K] {model : Model K} {start : K}
    (clock : Samples) (cap d : Nat) (w : List Scalar) (x : LiveStorage Id) (scratch : Nat)
    (perState perEdge : Nat)
    (registered : (x.worker \ x.shared).card ≤
      (run model (limits cap d clock) start w).after.states.length * perState +
      (run model (limits cap d clock) start w).after.cache.length * perEdge + scratch) :
    (x.worker \ x.shared).card ≤ max 1 cap * perState + w.length * perEdge + scratch := by
  obtain ⟨stateBound,cacheBound,charged,polls⟩ := residual_run_storage model start clock cap d w
  exact registered.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ stateBound)
      (Nat.mul_le_mul_right _ (cacheBound.trans (charged.trans polls)))) _)

end RegexRel.MatchRelE3
