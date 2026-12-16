module

public import RegexRel.CegarRefinement
public import RegexRel.BoundedSearch
public import RegexRel.RegexRelations
public import RegexRel.Policies
public import Mathlib.Data.Sum.Order

@[expose] public section

/-!
# Executable CEGAR loop and a checked bounded instantiation

The loop returns an abstract positive answer immediately. A counterexample or
an inconclusive abstract search only supplies a refinement hint. A negative
answer can come only from the concrete fallback. Every attempt asks the same
indexed budget supplier; refusal returns `unknown` and performs no search.

`runBounded` instantiates both searches with actual residual-machine breadth
search and closed-invariant checking. Its soundness theorem discharges the
generic scheduling contracts using those algorithms and the computed
abstraction theorem. In particular, abstraction soundness is not an input to
`runBounded_sound`.

Fuel is the maximum number of refinements, not the number of abstract calls.
Four refinements permit five abstract calls and at most one concrete call,
matching the Rust control-flow limit. Search budgets count word layers and
closure iterations; they are not Rust state counters or wall-clock durations.
-/

namespace RegexRel.CegarLoop

open CegarAbstraction CegarRefinement

universe u v
variable {C : Type u} {α : Type v}

inductive Relation where
  | equivalent
  | included
  deriving DecidableEq, Repr

def Holds (relation : Relation) (left right : Language α) : Prop :=
  match relation with
  | .equivalent => left = right
  | .included => left ≤ right

def BadWord (relation : Relation) (left right : Language α) (word : List α) : Prop :=
  match relation with
  | .equivalent => ¬ (word ∈ left ↔ word ∈ right)
  | .included => word ∈ left ∧ word ∉ right

theorem badWord_not_holds (relation : Relation) (left right : Language α)
    (word : List α) (h : BadWord relation left right word) :
    ¬ Holds relation left right := by
  cases relation with
  | equivalent =>
      intro heq
      exact h (by rw [show left = right from heq])
  | included => exact fun hsub => h.2 (hsub h.1)

def bad (relation : Relation) (left right : Bool) : Bool :=
  match relation with
  | .equivalent => decide (left ≠ right)
  | .included => left && !right

theorem bad_true_iff (relation : Relation) (left right : Bool) :
    bad relation left right = true ↔
      match relation with
      | .equivalent => ¬ (left = true ↔ right = true)
      | .included => left = true ∧ ¬ right = true := by
  cases relation <;> cases left <;> cases right <;> decide

theorem bad_false_iff (relation : Relation) (left right : Bool) :
    bad relation left right = false ↔
      match relation with
      | .equivalent => (left = true ↔ right = true)
      | .included => left = true → right = true := by
  cases relation <;> cases left <;> cases right <;> decide

def pairBad [DecidableEq C] (relation : Relation)
    (pair : Finset (Regex C) × Finset (Regex C)) : Bool :=
  bad relation (linearNullable pair.1) (linearNullable pair.2)

theorem pairBad_run_iff [DecidableEq C] (relation : Relation)
    (test : C → α → Bool) (left right : Regex C) (word : List α) :
    pairBad relation
      (((RegexDecision.residualMachine test left).product
        (RegexDecision.residualMachine test right)).run word) = true ↔
      BadWord relation (left.denote test) (right.denote test) word := by
  rw [Machine.product_run]
  change bad relation ((RegexDecision.residualMachine test left).accepts word)
    ((RegexDecision.residualMachine test right).accepts word) = true ↔ _
  rw [bad_true_iff]
  cases relation <;>
    simp only [BadWord, RegexDecision.residualMachine_correct]

theorem all_pairBad_false_iff [DecidableEq C] (relation : Relation)
    (test : C → α → Bool) (left right : Regex C) :
    (∀ word, pairBad relation
      (((RegexDecision.residualMachine test left).product
        (RegexDecision.residualMachine test right)).run word) = false) ↔
      Holds relation (left.denote test) (right.denote test) := by
  have pointwise (word : List α) : pairBad relation
      (((RegexDecision.residualMachine test left).product
        (RegexDecision.residualMachine test right)).run word) = false ↔
      match relation with
      | .equivalent => (word ∈ left.denote test ↔ word ∈ right.denote test)
      | .included => word ∈ left.denote test → word ∈ right.denote test := by
    rw [Machine.product_run]
    change bad relation ((RegexDecision.residualMachine test left).accepts word)
      ((RegexDecision.residualMachine test right).accepts word) = false ↔ _
    rw [bad_false_iff]
    cases relation <;> simp only [RegexDecision.residualMachine_correct]
  simp only [pointwise]
  cases relation with
  | equivalent =>
      exact ⟨fun h => Language.ext h, fun h word => by rw [show _ = _ from h]⟩
  | included => rfl

inductive Answer (α : Type v) where
  | yes
  | no (witness : Option (List α))
  | unknown
  deriving DecidableEq, Repr

def Answer.verdict : Answer α → Policies.Verdict
  | .yes => .yes
  | .no _ => .no
  | .unknown => .unknown

def Answer.Sound (relation : Relation) (left right : Language α) : Answer α → Prop
  | .yes => Holds relation left right
  | .no witness => ¬ Holds relation left right ∧
      ∀ word, witness = some word → BadWord relation left right word
  | .unknown => True

theorem Answer.sound_verdict (relation : Relation) (left right : Language α)
    (answer : Answer α) (h : answer.Sound relation left right) :
    Policies.Sound (Holds relation left right) answer.verdict := by
  cases answer with
  | yes => exact h
  | no witness => exact h.1
  | unknown => trivial

def fromBounded : BoundedSearch.Result α → Answer α
  | .found word => .no (some word)
  | .exhausted => .yes
  | .unknown => .unknown

def hint : BoundedSearch.Result α → Option (List α)
  | .found word => some word
  | _ => none

def isExhausted : BoundedSearch.Result α → Bool
  | .exhausted => true
  | _ => false

theorem isExhausted_iff (result : BoundedSearch.Result α) :
    isExhausted result = true ↔ result = .exhausted := by
  cases result <;> simp [isExhausted]

structure Bounds where
  witnessLayers : Nat
  closureRounds : Nat
  deriving DecidableEq, Repr

def boundedAttempt [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (bounds : Bounds) : BoundedSearch.Result α :=
  BoundedSearch.run
    ((RegexDecision.residualMachine test left).product
      (RegexDecision.residualMachine test right))
    (pairBad relation) bounds.witnessLayers bounds.closureRounds

theorem boundedAttempt_found [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (bounds : Bounds) (word : List α)
    (h : boundedAttempt relation test left right bounds = .found word) :
    BadWord relation (left.denote test) (right.denote test) word ∧
      ∀ other, BadWord relation (left.denote test) (right.denote test) other →
        word.length ≤ other.length := by
  have found := BoundedSearch.run_found_shortest
    ((RegexDecision.residualMachine test left).product
      (RegexDecision.residualMachine test right))
    (pairBad relation) bounds.witnessLayers bounds.closureRounds word h
  exact ⟨(pairBad_run_iff relation test left right word).mp found.1,
    fun other ho => found.2 other ((pairBad_run_iff relation test left right other).mpr ho)⟩

theorem boundedAttempt_exhausted [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (bounds : Bounds) (h : boundedAttempt relation test left right bounds = .exhausted) :
    Holds relation (left.denote test) (right.denote test) := by
  exact (all_pairBad_false_iff relation test left right).mp
    (BoundedSearch.run_exhausted_sound
      ((RegexDecision.residualMachine test left).product
        (RegexDecision.residualMachine test right))
      (pairBad relation) bounds.witnessLayers bounds.closureRounds h)

theorem boundedAttempt_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C) (bounds : Bounds) :
    (fromBounded (boundedAttempt relation test left right bounds)).Sound relation
      (left.denote test) (right.denote test) := by
  cases h : boundedAttempt relation test left right bounds with
  | found word =>
      have hw := (boundedAttempt_found relation test left right bounds word h).1
      exact ⟨badWord_not_holds relation _ _ word hw, fun other heq => by
        cases heq
        exact hw⟩
  | exhausted => exact boundedAttempt_exhausted relation test left right bounds h
  | unknown => trivial

structure Report (α : Type v) where
  answer : Answer α
  abstractCalls : Nat := 0
  refinements : Nat := 0
  concreteCalls : Nat := 0
  deriving DecidableEq, Repr

def afterAttempt (report : Report α) : Report α :=
  { report with abstractCalls := report.abstractCalls + 1 }

def afterRefinement (report : Report α) : Report α where
  answer := report.answer
  abstractCalls := report.abstractCalls + 1
  refinements := report.refinements + 1
  concreteCalls := report.concreteCalls

def fallback (concrete : Nat → Option (Answer α)) (index : Nat) : Report α :=
  match concrete index with
  | none => { answer := .unknown }
  | some answer => { answer, concreteCalls := 1 }

/-- Generic control flow. Soundness contracts are discharged for the actual
bounded algorithms below and for the finite complete fallback in the next stage. -/
def loop (pool : List (Regex C))
    (probe : Finset (Marker pool) → Nat → Option (BoundedSearch.Result (Sum α (Marker pool))))
    (concrete : Nat → Option (Answer α)) :
    Nat → Finset (Marker pool) → Nat → Report α
  | fuel, active, index =>
      match probe active index with
      | none => { answer := .unknown }
      | some result =>
          if isExhausted result then { answer := .yes, abstractCalls := 1 }
          else
            match fuel with
            | 0 => afterAttempt (fallback concrete (index + 1))
            | fuel + 1 =>
                if active = ∅ then afterAttempt (fallback concrete (index + 1))
                else afterRefinement
                  (loop pool probe concrete fuel (refineActive pool active (hint result))
                    (index + 1))

theorem fallback_sound (relation : Relation) (left right : Language α)
    (concrete : Nat → Option (Answer α))
    (hconcrete : ∀ index answer, concrete index = some answer →
      answer.Sound relation left right) (index : Nat) :
    (fallback concrete index).answer.Sound relation left right := by
  cases h : concrete index with
  | none => simp [fallback, h, Answer.Sound]
  | some answer => simpa [fallback, h] using hconcrete index answer h

theorem loop_sound (pool : List (Regex C)) (relation : Relation)
    (left right : Language α)
    (probe : Finset (Marker pool) → Nat → Option (BoundedSearch.Result (Sum α (Marker pool))))
    (concrete : Nat → Option (Answer α))
    (hprobe : ∀ active index, probe active index = some .exhausted →
      Holds relation left right)
    (hconcrete : ∀ index answer, concrete index = some answer →
      answer.Sound relation left right)
    (fuel : Nat) (active : Finset (Marker pool)) (index : Nat) :
    (loop pool probe concrete fuel active index).answer.Sound relation left right := by
  induction fuel generalizing active index with
  | zero =>
      rw [loop]
      cases hp : probe active index with
      | none => trivial
      | some result =>
          dsimp only
          split
          next h => exact hprobe active index ((isExhausted_iff result).mp h ▸ hp)
          next h => exact fallback_sound relation left right concrete hconcrete (index + 1)
  | succ fuel ih =>
      rw [loop]
      cases hp : probe active index with
      | none => trivial
      | some result =>
          dsimp only
          split
          next h => exact hprobe active index ((isExhausted_iff result).mp h ▸ hp)
          next h =>
            split
            next ha => exact fallback_sound relation left right concrete hconcrete (index + 1)
            next ha => exact ih _ _

/-- These are counts of executed calls. Refused budget requests count as no call. -/
theorem loop_bounds (pool : List (Regex C))
    (probe : Finset (Marker pool) → Nat → Option (BoundedSearch.Result (Sum α (Marker pool))))
    (concrete : Nat → Option (Answer α))
    (fuel : Nat) (active : Finset (Marker pool)) (index : Nat) :
    (loop pool probe concrete fuel active index).abstractCalls ≤ fuel + 1 ∧
    (loop pool probe concrete fuel active index).refinements ≤ fuel ∧
    (loop pool probe concrete fuel active index).refinements ≤ active.card ∧
    (loop pool probe concrete fuel active index).concreteCalls ≤ 1 := by
  change (fun report : Report α => report.abstractCalls ≤ fuel + 1 ∧
    report.refinements ≤ fuel ∧ report.refinements ≤ active.card ∧
    report.concreteCalls ≤ 1) (loop pool probe concrete fuel active index)
  have hf (i : Nat) : (fallback concrete i).abstractCalls = 0 ∧
      (fallback concrete i).refinements = 0 ∧ (fallback concrete i).concreteCalls ≤ 1 := by
    cases h : concrete i <;> simp [fallback, h]
  induction fuel generalizing active index with
  | zero =>
      rw [loop]
      cases hp : probe active index with
      | none => simp
      | some result =>
          dsimp only
          split
          next h => simp
          next h =>
            obtain ⟨ha, hr, hc⟩ := hf (index + 1)
            simp [afterAttempt, ha, hr, hc]
  | succ fuel ih =>
      rw [loop]
      cases hp : probe active index with
      | none => simp
      | some result =>
          dsimp only
          split
          next h => simp
          next h =>
            split
            next ha =>
              obtain ⟨hca, hr, hc⟩ := hf (index + 1)
              simp [afterAttempt, hca, hr, hc]
            next ha =>
              have decrease := refineActive_card_lt pool active (hint result)
                (Finset.nonempty_iff_ne_empty.mpr ha)
              obtain ⟨hca, hr, hcard, hc⟩ :=
                ih (refineActive pool active (hint result)) (index + 1)
              simp only [afterRefinement]
              exact ⟨by omega, by omega, by omega, hc⟩

/-- Abstract counterexamples are never returned as concrete counterexamples. -/
theorem loop_negative_origin (pool : List (Regex C))
    (probe : Finset (Marker pool) → Nat → Option (BoundedSearch.Result (Sum α (Marker pool))))
    (concrete : Nat → Option (Answer α))
    (fuel : Nat) (active : Finset (Marker pool)) (index : Nat)
    (witness : Option (List α))
    (h : (loop pool probe concrete fuel active index).answer = .no witness) :
    ∃ next, concrete next = some (.no witness) := by
  have hf (i : Nat) (hh : (fallback concrete i).answer = .no witness) :
      ∃ next, concrete next = some (.no witness) := by
    cases hc : concrete i with
    | none => simp [fallback, hc] at hh
    | some answer =>
        have heq : answer = .no witness := by simpa [fallback, hc] using hh
        exact ⟨i, heq ▸ hc⟩
  induction fuel generalizing active index with
  | zero =>
      rw [loop] at h
      cases hp : probe active index with
      | none => simp [hp] at h
      | some result =>
          simp only [hp] at h
          split at h
          next hs => cases h
          next hs => exact hf (index + 1) h
  | succ fuel ih =>
      rw [loop] at h
      cases hp : probe active index with
      | none => simp [hp] at h
      | some result =>
          simp only [hp] at h
          split at h
          next hs => cases h
          next hs =>
            split at h
            next ha => exact hf (index + 1) h
            next ha => exact ih _ _ h

/-- Tagged literals precede marker IDs for the bounded reference search.
Only shortest length, not Rust's byte-lexical tie-breaking, is used below. -/
local instance taggedOrder {M : Type u} [LinearOrder α] [LinearOrder M] :
    LinearOrder (Sum α M) := Sum.Lex.linearOrder

def boundedProbe [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (pool : List (Regex C)) (budgets : Nat → Option Bounds)
    (active : Finset (Marker pool)) (index : Nat) :
    Option (BoundedSearch.Result (Sum α (Marker pool))) :=
  (budgets index).map fun bounds => boundedAttempt relation (taggedTest test)
    (abstract pool active left) (abstract pool active right) bounds

def boundedConcrete [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (budgets : Nat → Option Bounds) (index : Nat) : Option (Answer α) :=
  (budgets index).map fun bounds => fromBounded (boundedAttempt relation test left right bounds)

theorem boundedProbe_positive [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (pool : List (Regex C)) (budgets : Nat → Option Bounds)
    (active : Finset (Marker pool)) (index : Nat)
    (h : boundedProbe relation test left right pool budgets active index = some .exhausted) :
    Holds relation (left.denote test) (right.denote test) := by
  cases hb : budgets index with
  | none => simp [boundedProbe, hb] at h
  | some bounds =>
      have checked : boundedAttempt relation (taggedTest test)
          (abstract pool active left) (abstract pool active right) bounds = .exhausted := by
        simpa [boundedProbe, hb] using h
      have ha := boundedAttempt_exhausted relation (taggedTest test)
        (abstract pool active left) (abstract pool active right) bounds checked
      cases relation with
      | equivalent => exact abstract_equivalent pool active test left right ha
      | included => exact abstract_included pool active test left right ha

theorem boundedConcrete_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (budgets : Nat → Option Bounds) (index : Nat) (answer : Answer α)
    (h : boundedConcrete relation test left right budgets index = some answer) :
    answer.Sound relation (left.denote test) (right.denote test) := by
  cases hb : budgets index with
  | none => simp [boundedConcrete, hb] at h
  | some bounds =>
      have heq : fromBounded (boundedAttempt relation test left right bounds) = answer := by
        simpa [boundedConcrete, hb] using h
      rw [← heq]
      exact boundedAttempt_sound relation test left right bounds

def runBounded [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds) : Report α :=
  let pool := selectCandidates capacity left right
  loop pool (boundedProbe relation test left right pool budgets)
    (boundedConcrete relation test left right budgets) maxRefinements Finset.univ 0

theorem runBounded_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation test left right capacity maxRefinements budgets).answer.Sound
      relation (left.denote test) (right.denote test) := by
  apply loop_sound
  · exact boundedProbe_positive relation test left right _ budgets
  · exact boundedConcrete_sound relation test left right budgets

/-- The checked loop composes with the existing public-AST normalization proof. -/
theorem runBounded_public_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation test (PublicAst.normalize left) (PublicAst.normalize right)
      capacity maxRefinements budgets).answer.Sound relation
      (PublicAst.denote test left) (PublicAst.denote test right) := by
  simpa only [PublicAst.normalize_correct] using runBounded_sound relation test
    (PublicAst.normalize left) (PublicAst.normalize right) capacity maxRefinements budgets

theorem runBounded_bounds [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation test left right capacity maxRefinements budgets).abstractCalls ≤
        maxRefinements + 1 ∧
    (runBounded relation test left right capacity maxRefinements budgets).refinements ≤
        min maxRefinements capacity ∧
    (runBounded relation test left right capacity maxRefinements budgets).concreteCalls ≤ 1 := by
  let pool := selectCandidates capacity left right
  obtain ⟨ha, hr, hc, hf⟩ := loop_bounds pool
    (boundedProbe relation test left right pool budgets)
    (boundedConcrete relation test left right budgets) maxRefinements Finset.univ 0
  have hpool : (Finset.univ : Finset (Marker pool)).card ≤ capacity := by
    simpa using selectCandidates_length capacity left right
  exact ⟨ha, le_min hr (Nat.le_trans hc hpool), hf⟩

theorem runBounded_default_bounds [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (budgets : Nat → Option Bounds) :
    (runBounded relation test left right 8 4 budgets).abstractCalls ≤ 5 ∧
    (runBounded relation test left right 8 4 budgets).refinements ≤ 4 ∧
    (runBounded relation test left right 8 4 budgets).concreteCalls ≤ 1 :=
  runBounded_bounds relation test left right 8 4 budgets

theorem runBounded_no_shortest [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (witness : Option (List α))
    (h : (runBounded relation test left right capacity maxRefinements budgets).answer =
      .no witness) :
    ∃ word, witness = some word ∧
      BadWord relation (left.denote test) (right.denote test) word ∧
      ∀ other, BadWord relation (left.denote test) (right.denote test) other →
        word.length ≤ other.length := by
  obtain ⟨index, horigin⟩ := loop_negative_origin
    (selectCandidates capacity left right)
    (boundedProbe relation test left right (selectCandidates capacity left right) budgets)
    (boundedConcrete relation test left right budgets) maxRefinements Finset.univ 0 witness h
  cases hb : budgets index with
  | none => simp [boundedConcrete, hb] at horigin
  | some bounds =>
      have heq : fromBounded (boundedAttempt relation test left right bounds) = .no witness := by
        simpa [boundedConcrete, hb] using horigin
      cases ha : boundedAttempt relation test left right bounds with
      | exhausted => simp [ha, fromBounded] at heq
      | unknown => simp [ha, fromBounded] at heq
      | found word =>
          have hw : witness = some word := by simpa [ha, fromBounded, eq_comm] using heq
          exact ⟨word, hw, boundedAttempt_found relation test left right bounds word ha⟩

theorem runBounded_initial_budget_refusal [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (capacity maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (denied : budgets 0 = none) :
    runBounded relation test left right capacity maxRefinements budgets =
      { answer := .unknown } := by
  cases maxRefinements <;> simp [runBounded, loop, boundedProbe, denied]

end RegexRel.CegarLoop
