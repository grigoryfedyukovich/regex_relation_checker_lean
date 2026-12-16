module

public import RegexRel.CegarLoop
public import RegexRel.AlgorithmAgreement

@[expose] public section

/-!
# CEGAR agreement and resource contracts

`runComplete` is the same executable refinement loop with the checked bounded
abstract search and a total finite Antimirov fallback. It never returns unknown.
Its equivalence and inclusion decisions agree with the existing total Antimirov
and Thompson procedures for every regex over the finite ordered alphabet.

Bounded runs have a weaker, appropriate contract: definitive answers agree;
unknown outcomes and which search finishes under a resource cap may differ.
The deadline model below describes cooperative checks against one fixed
deadline, not a hard bound on the time taken by Lean evaluation or Rust code.

The scalar allocation model records the checked arithmetic in Rust Fix02.
Separating scalar numbers does not alone establish freshness against literals
or classes. Stage13's disjoint tagged alphabet supplies that property for this
reference algorithm; the Rust implementation also checks the original ASTs.
-/

namespace RegexRel.CegarAgreement

open CegarAbstraction CegarLoop

universe u v
variable {C : Type u} {α : Type v}

def decideRelation [DecidableEq C] [Fintype α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) : Bool :=
  match relation with
  | .equivalent => RegexDecision.equivalent test left right
  | .included => RegexDecision.included test left right

theorem decideRelation_correct [DecidableEq C] [Fintype α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) :
    decideRelation relation test left right = true ↔
      Holds relation (left.denote test) (right.denote test) := by
  cases relation with
  | equivalent => exact RegexDecision.equivalent_correct test left right
  | included => exact RegexDecision.included_correct test left right

def totalAnswer [DecidableEq C] [Fintype α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) : Answer α :=
  if decideRelation relation test left right then .yes else .no none

theorem totalAnswer_sound [DecidableEq C] [Fintype α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) :
    (totalAnswer relation test left right).Sound relation (left.denote test) (right.denote test) := by
  unfold totalAnswer
  split
  next h => exact (decideRelation_correct relation test left right).mp h
  next h =>
    exact ⟨fun hp => h ((decideRelation_correct relation test left right).mpr hp),
      fun word heq => by cases heq⟩

theorem totalAnswer_definitive [DecidableEq C] [Fintype α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) :
    (totalAnswer relation test left right).verdict ≠ .unknown := by
  unfold totalAnswer
  split <;> simp [Answer.verdict]

/-- Scheduling cannot manufacture unknown when every budget request is granted
and the concrete fallback is definitive. Abstract searches may be inconclusive. -/
theorem loop_definitive (pool : List (Regex C))
    (probe : Finset (Marker pool) → Nat → Option (BoundedSearch.Result (Sum α (Marker pool))))
    (concrete : Nat → Option (Answer α))
    (hprobe : ∀ active index, ∃ result, probe active index = some result)
    (hconcrete : ∀ index, (fallback concrete index).answer.verdict ≠ .unknown)
    (fuel : Nat) (active : Finset (Marker pool)) (index : Nat) :
    (loop pool probe concrete fuel active index).answer.verdict ≠ .unknown := by
  induction fuel generalizing active index with
  | zero =>
      obtain ⟨result, hp⟩ := hprobe active index
      rw [loop, hp]
      dsimp only
      split
      next h => simp [Answer.verdict]
      next h => exact hconcrete (index + 1)
  | succ fuel ih =>
      obtain ⟨result, hp⟩ := hprobe active index
      rw [loop, hp]
      dsimp only
      split
      next h => simp [Answer.verdict]
      next h =>
        split
        next ha => exact hconcrete (index + 1)
        next ha => exact ih _ _

def runComplete [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) : Report α :=
  let pool := selectCandidates capacity left right
  loop pool (boundedProbe relation test left right pool (fun _ => some abstractBounds))
    (fun _ => some (totalAnswer relation test left right)) maxRefinements Finset.univ 0

theorem runComplete_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation test left right capacity maxRefinements abstractBounds).answer.Sound
      relation (left.denote test) (right.denote test) := by
  apply loop_sound
  · exact boundedProbe_positive relation test left right _ (fun _ => some abstractBounds)
  · intro index answer h
    have heq : totalAnswer relation test left right = answer := Option.some.inj h
    rw [← heq]
    exact totalAnswer_sound relation test left right

theorem runComplete_definitive [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation test left right capacity maxRefinements abstractBounds).answer.verdict ≠
      .unknown := by
  apply loop_definitive
  · intro active index
    exact ⟨_, rfl⟩
  · intro index
    exact totalAnswer_definitive relation test left right

theorem runComplete_verdict [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    (runComplete relation test left right capacity maxRefinements abstractBounds).answer.verdict =
      (totalAnswer relation test left right).verdict := by
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (runComplete_sound relation test left right capacity maxRefinements abstractBounds))
    (Answer.sound_verdict relation _ _ _ (totalAnswer_sound relation test left right))
    (runComplete_definitive relation test left right capacity maxRefinements abstractBounds)
    (totalAnswer_definitive relation test left right)

def completeDecision [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) : Bool :=
  decide ((runComplete relation test left right capacity maxRefinements abstractBounds).answer.verdict =
    .yes)

theorem completeDecision_eq_decideRelation [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation test left right capacity maxRefinements abstractBounds =
      decideRelation relation test left right := by
  unfold completeDecision
  rw [runComplete_verdict]
  cases h : decideRelation relation test left right <;>
    simp [totalAnswer, h, Answer.verdict]

theorem completeDecision_correct [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation test left right capacity maxRefinements abstractBounds = true ↔
      Holds relation (left.denote test) (right.denote test) := by
  rw [completeDecision_eq_decideRelation, decideRelation_correct]

theorem cegar_equivalent_eq_partial [DecidableEq C] [Fintype α] [LinearOrder α]
    (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent test left right capacity maxRefinements abstractBounds =
      RegexDecision.equivalent test left right :=
  completeDecision_eq_decideRelation .equivalent test left right capacity maxRefinements abstractBounds

theorem cegar_included_eq_partial [DecidableEq C] [Fintype α] [LinearOrder α]
    (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .included test left right capacity maxRefinements abstractBounds =
      RegexDecision.included test left right :=
  completeDecision_eq_decideRelation .included test left right capacity maxRefinements abstractBounds

theorem cegar_equivalent_eq_thompson [DecidableEq C] [Fintype α] [LinearOrder α]
    (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent test left right capacity maxRefinements abstractBounds =
      Search.decideEquivalent (thompsonMachine test left) (thompsonMachine test right) := by
  rw [cegar_equivalent_eq_partial, thompson_equivalent_eq_partial]

theorem cegar_included_eq_thompson [DecidableEq C] [Fintype α] [LinearOrder α]
    (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .included test left right capacity maxRefinements abstractBounds =
      Search.decideIncluded (thompsonMachine test left) (thompsonMachine test right) := by
  rw [cegar_included_eq_partial, thompson_included_eq_partial]

/-- The complete equivalence result also characterizes agreement of the
independent Brzozowski matcher on every word, with no bounded test corpus. -/
theorem cegar_equivalent_brzozowski [DecidableEq C] [Fintype α] [LinearOrder α]
    (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision .equivalent test left right capacity maxRefinements abstractBounds = true ↔
      ∀ word, Regex.brzozowskiMatch test left word = Regex.brzozowskiMatch test right word := by
  rw [cegar_equivalent_eq_partial, RegexDecision.equivalent_brzozowski]

theorem bounded_complete_agreement [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (abstractBounds : Bounds)
    (hdef : (runBounded relation test left right capacity maxRefinements budgets).answer.verdict ≠
      .unknown) :
    (runBounded relation test left right capacity maxRefinements budgets).answer.verdict =
      (runComplete relation test left right capacity maxRefinements abstractBounds).answer.verdict := by
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (runBounded_sound relation test left right capacity maxRefinements budgets))
    (Answer.sound_verdict relation _ _ _
      (runComplete_sound relation test left right capacity maxRefinements abstractBounds))
    hdef (runComplete_definitive relation test left right capacity maxRefinements abstractBounds)

/-- Different bounded configurations may stop differently, but cannot contradict
one another when they both produce a definitive answer. -/
theorem bounded_definitive_agreement [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacityA refinementsA capacityB refinementsB : Nat)
    (budgetsA budgetsB : Nat → Option Bounds)
    (hA : (runBounded relation test left right capacityA refinementsA budgetsA).answer.verdict ≠
      .unknown)
    (hB : (runBounded relation test left right capacityB refinementsB budgetsB).answer.verdict ≠
      .unknown) :
    (runBounded relation test left right capacityA refinementsA budgetsA).answer.verdict =
      (runBounded relation test left right capacityB refinementsB budgetsB).answer.verdict := by
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (runBounded_sound relation test left right capacityA refinementsA budgetsA))
    (Answer.sound_verdict relation _ _ _
      (runBounded_sound relation test left right capacityB refinementsB budgetsB)) hA hB

/-- Cooperative remaining budget against one fixed deadline, in abstract ticks. -/
def remaining (deadline now : Nat) : Option Nat :=
  if now < deadline then some (deadline - now) else none

theorem remaining_some (deadline now duration : Nat)
    (h : remaining deadline now = some duration) :
    0 < duration ∧ duration = deadline - now := by
  unfold remaining at h
  split at h
  next hlt =>
    have heq := Option.some.inj h
    exact ⟨by omega, heq.symm⟩
  next hlt => cases h

theorem remaining_none_iff (deadline now : Nat) :
    remaining deadline now = none ↔ deadline ≤ now := by
  simp [remaining]

theorem remaining_nonincreasing (deadline earlier later first second : Nat)
    (ordered : earlier ≤ later)
    (hfirst : remaining deadline earlier = some first)
    (hsecond : remaining deadline later = some second) : second ≤ first := by
  have h1 := (remaining_some deadline earlier first hfirst).2
  have h2 := (remaining_some deadline later second hsecond).2
  omega

/-- `allocate` relates a positive remaining duration to abstract search budgets.
No relation between ticks and physical running time is assumed or concluded. -/
def deadlinePlan (deadline : Nat) (clock : Nat → Nat) (allocate : Nat → Bounds)
    (index : Nat) : Option Bounds :=
  (remaining deadline (clock index)).map allocate

theorem deadlinePlan_refuses (deadline : Nat) (clock : Nat → Nat) (allocate : Nat → Bounds)
    (index : Nat) (expired : deadline ≤ clock index) :
    deadlinePlan deadline clock allocate index = none := by
  simp [deadlinePlan, (remaining_none_iff deadline (clock index)).mpr expired]

/-- The Fix02 allocator's mathematical domain starts beyond the surrogate range. -/
def markerBase : Nat := 0xE000
def scalarLimit : Nat := 0x110000
def markerCapacity : Nat := scalarLimit - markerBase

def markerCode (index : Nat) : Option Nat :=
  if index < markerCapacity then some (markerBase + index) else none

theorem markerCode_some (index code : Nat) (h : markerCode index = some code) :
    index < markerCapacity ∧ code = markerBase + index ∧
      0xE000 ≤ code ∧ code ≤ 0x10FFFF := by
  unfold markerCode at h
  split at h
  next hlt =>
    have heq := Option.some.inj h
    refine ⟨hlt, heq.symm, ?_, ?_⟩ <;>
      dsimp [markerBase, markerCapacity, scalarLimit] at * <;> omega
  next hlt => cases h

theorem markerCode_injective (first second code : Nat)
    (hfirst : markerCode first = some code) (hsecond : markerCode second = some code) :
    first = second := by
  have hf := (markerCode_some first code hfirst).2.1
  have hs := (markerCode_some second code hsecond).2.1
  omega

theorem markerCode_exhausted (index : Nat) (h : markerCapacity ≤ index) :
    markerCode index = none := by
  simp [markerCode, Nat.not_lt.mpr h]

theorem markerCode_first : markerCode 0 = some 0xE000 := by decide
theorem markerCode_last : markerCode (markerCapacity - 1) = some 0x10FFFF := by decide
theorem markerCode_no_wraparound : markerCode markerCapacity = none := by decide

end RegexRel.CegarAgreement
