module

public import RegexRel.ENFA
public import RegexRel.NFA
public import RegexRel.Search

@[expose] public section

/-!
# Executable epsilon elimination

For each seed state we saturate the finite epsilon graph. A proposed successor
is treated as a letter of an auxiliary machine; absent edges act as harmless
self loops. The union of these finite closures computes precisely mathlib's
inductively defined epsilon closure. No inhabited-state assumption is needed.

The resulting finite NFA and its executable subset machine accept exactly the
language of the original epsilon graph. This algorithm uses an enumerated
finite state carrier, independently of Rust's worklist and bitset layout.
-/

namespace RegexRel

universe u v

namespace FinNFA

variable {α : Type u} {σ : Type v} [DecidableEq σ]

def toMathlib (N : FinNFA α σ) : NFA α σ where
  start := {q | q ∈ N.start}
  step q a := {r | r ∈ N.step q a}
  accept := {q | N.accept q = true}

theorem runFrom_coe (N : FinNFA α σ) (states : Finset σ) (word : List α) :
    {q | q ∈ N.toMachine.runFrom states word} =
      N.toMathlib.evalFrom {q | q ∈ states} word := by
  induction word generalizing states with
  | nil => rfl
  | cons a word ih =>
      change {q | q ∈ N.toMachine.runFrom (N.post states a) word} = _
      rw [ih, NFA.evalFrom_cons]
      congr 1
      ext q
      simp [post, NFA.mem_stepSet, toMathlib]

theorem accepts_iff_mathlib (N : FinNFA α σ) (word : List α) :
    N.toMachine.accepts word = true ↔ word ∈ N.toMathlib.accepts := by
  rw [NFA.mem_accepts]
  change decide (∃ q ∈ N.toMachine.runFrom N.start word, N.accept q = true) = true ↔
    ∃ q, N.accept q = true ∧ q ∈ N.toMathlib.evalFrom {q | q ∈ N.start} word
  rw [← runFrom_coe]
  simp only [decide_eq_true_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, hq, ha⟩ => ⟨q, ha, hq⟩, fun ⟨q, ha, hq⟩ => ⟨q, hq, ha⟩⟩

end FinNFA

namespace FinENFA

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]

def epsilonMachine (N : FinENFA α σ) (seed : σ) : Machine σ σ where
  start := seed
  step q r := if N.edge q none r then r else q
  accept _ := false

def closeFrom (N : FinENFA α σ) (q : σ) : Finset σ :=
  (Search.saturate (N.epsilonMachine q) {q}).states

theorem closeFrom_correct (N : FinENFA α σ) (q r : σ) :
    r ∈ N.closeFrom q ↔ r ∈ N.toMathlib.εClosure {q} := by
  constructor
  · intro hr
    apply (Search.saturate (N.epsilonMachine q) {q}).inductionPrinciple
      (fun r => r ∈ N.toMathlib.εClosure {q}) ?_ ?_ r hr
    · intro s hs
      exact N.toMathlib.subset_εClosure {q} (by simpa using hs)
    · intro s t hs
      change (if N.edge s none t then t else s) ∈ N.toMathlib.εClosure {q}
      split
      · next he => exact N.toMathlib.mem_εClosure_of_mem_step he hs
      · exact hs
  · intro hr
    induction hr using εNFA.εClosure_induction with
    | base s hs =>
        apply (Search.saturate (N.epsilonMachine q) {q}).contains
        simpa using hs
    | step s t he hs ih =>
        have h := (Search.saturate (N.epsilonMachine q) {q}).closed s ih t
        change (if N.edge s none t then t else s) ∈ N.closeFrom q at h
        have he' : N.edge s none t = true := he
        simpa only [he', ↓reduceIte] using h

def epsilonClosure (N : FinENFA α σ) (states : Finset σ) : Finset σ :=
  states.biUnion N.closeFrom

theorem epsilonClosure_correct (N : FinENFA α σ) (states : Finset σ) (q : σ) :
    q ∈ N.epsilonClosure states ↔ q ∈ N.toMathlib.εClosure {q | q ∈ states} := by
  rw [εNFA.mem_εClosure_iff_exists]
  simp only [epsilonClosure, Finset.mem_biUnion, Set.mem_ofPred_eq, closeFrom_correct]

/-- Epsilon closure before the first symbol and after every consuming edge. -/
def eliminate (N : FinENFA α σ) : FinNFA α σ where
  start := N.epsilonClosure N.start
  step q a := N.epsilonClosure (Finset.univ.filter (fun r => N.edge q (some a) r = true))
  accept := N.accept

theorem eliminate_toMathlib (N : FinENFA α σ) :
    N.eliminate.toMathlib = N.toMathlib.toNFA := by
  have hstart : {q | q ∈ N.epsilonClosure N.start} =
      N.toMathlib.εClosure {q | q ∈ N.start} := by
    ext q
    exact N.epsilonClosure_correct N.start q
  have hstep : (fun q a => {r | r ∈ N.epsilonClosure
      (Finset.univ.filter (fun r => N.edge q (some a) r = true))}) =
      (fun q a => N.toMathlib.εClosure {r | N.edge q (some a) r = true}) := by
    funext q a
    ext r
    rw [Set.mem_ofPred_eq, epsilonClosure_correct]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases N
  simp only [eliminate, FinNFA.toMathlib, toMathlib, εNFA.toNFA] at *
  congr

theorem eliminate_correct (N : FinENFA α σ) (word : List α) :
    N.eliminate.toMachine.accepts word = true ↔ N.Accepts word := by
  rw [FinNFA.accepts_iff_mathlib, eliminate_toMathlib]
  exact (N.accepts_iff_eliminated word).symm

end FinENFA
end RegexRel
