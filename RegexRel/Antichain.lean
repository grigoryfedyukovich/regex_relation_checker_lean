module

public import RegexRel.NFA
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Antichain coverage certificates

The executable checker validates the actual subset-coverage invariant: a stored
smaller right subset can cover a larger one. Its soundness is proved directly
for every word, without an assumed inclusion algorithm or a semantic oracle.
-/

namespace RegexRel.Antichain

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}
variable [DecidableEq σ] [DecidableEq τ]

abbrev Certificate (σ : Type v) (τ : Type w) := Finset (σ × Finset τ)

def Covered (cert : Certificate σ τ) (q : σ) (states : Finset τ) : Prop :=
  ∃ pair ∈ cert, pair.1 = q ∧ pair.2 ⊆ states

instance (cert : Certificate σ τ) (q : σ) (states : Finset τ) :
    Decidable (Covered cert q states) := by
  unfold Covered
  infer_instance

omit [DecidableEq σ] [DecidableEq τ] in
theorem covered_mono (cert : Certificate σ τ) {q : σ} {small large : Finset τ}
    (h : small ⊆ large) (covered : Covered cert q small) : Covered cert q large := by
  obtain ⟨pair, hp, hq, hs⟩ := covered
  exact ⟨pair, hp, hq, fun _ hx => h (hs hx)⟩

def LocallyValid (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ) : Prop :=
  ∀ pair ∈ cert,
    (A.accept pair.1 = true → B.acceptSet pair.2 = true) ∧
    (∀ a, ∀ q ∈ A.step pair.1 a, Covered cert q (B.post pair.2 a))

def Valid (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ) : Prop :=
  (∀ q ∈ A.start, Covered cert q B.start) ∧ LocallyValid A B cert

instance [Fintype α] (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ) :
    Decidable (LocallyValid A B cert) := by
  unfold LocallyValid
  infer_instance

instance [Fintype α] (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ) :
    Decidable (Valid A B cert) := by
  unfold Valid
  infer_instance

def check [Fintype α] (A : FinNFA α σ) (B : FinNFA α τ)
    (cert : Certificate σ τ) : Bool :=
  decide (Valid A B cert)

omit [DecidableEq σ] in
theorem covered_sound (A : FinNFA α σ) (B : FinNFA α τ) (cert : Certificate σ τ)
    (valid : LocallyValid A B cert) (word : List α) :
    ∀ q states, Covered cert q states →
      A.AcceptsFrom q word → B.AcceptsSet states word := by
  induction word with
  | nil =>
      intro q states hc ha
      obtain ⟨pair, hp, hq, hs⟩ := hc
      have hb : B.acceptSet pair.2 = true :=
        (valid pair hp).1 (by simpa [hq, FinNFA.AcceptsFrom] using ha)
      exact B.acceptsSet_mono hs [] ((B.acceptsSet_nil pair.2).mpr hb)
  | cons a word ih =>
      intro q states hc ha
      obtain ⟨pair, hp, hq, hs⟩ := hc
      obtain ⟨next, hn, hw⟩ := ha
      have hc' := (valid pair hp).2 a next (by simpa [hq] using hn)
      have hb := ih next (B.post states a)
        (covered_mono cert (B.post_mono hs a) hc') hw
      exact (B.acceptsSet_cons states a word).mpr hb

theorem check_sound [Fintype α] (A : FinNFA α σ) (B : FinNFA α τ)
    (cert : Certificate σ τ) (checked : check A B cert = true) (word : List α) :
    A.toMachine.accepts word = true → B.toMachine.accepts word = true := by
  have valid : Valid A B cert := of_decide_eq_true checked
  intro ha
  obtain ⟨q, hq, hw⟩ := (A.subset_accepts_spec word).mp ha
  exact (B.subset_accepts_spec word).mpr
    (covered_sound A B cert valid.2 word q B.start (valid.1 q hq) hw)

/-- Keep minimal right subsets for each left state. -/
def insertMinimal (cert : Certificate σ τ) (q : σ) (states : Finset τ) :
    Certificate σ τ :=
  if Covered cert q states then cert
  else insert (q, states) (cert.filter (fun pair => pair.1 ≠ q ∨ ¬ states ⊆ pair.2))

theorem inserted_covered (cert : Certificate σ τ) (q : σ) (states : Finset τ) :
    Covered (insertMinimal cert q states) q states := by
  unfold insertMinimal
  split
  · assumption
  · exact ⟨(q, states), Finset.mem_insert_self _ _, rfl, Finset.Subset.refl _⟩

theorem insertion_preserves_coverage (cert : Certificate σ τ) (q : σ) (states : Finset τ)
    {r : σ} {old : Finset τ} (h : Covered cert r old) :
    Covered (insertMinimal cert q states) r old := by
  unfold insertMinimal
  split
  · exact h
  · obtain ⟨pair, hp, hr, hs⟩ := h
    by_cases keep : pair.1 ≠ q ∨ ¬ states ⊆ pair.2
    · exact ⟨pair, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, keep⟩), hr, hs⟩
    · have hq : pair.1 = q := by
        by_contra hn
        exact keep (Or.inl hn)
      have hsmall : states ⊆ pair.2 := by
        by_contra hn
        exact keep (Or.inr hn)
      exact ⟨(q, states), Finset.mem_insert_self _ _, hq.symm.trans hr,
        fun _ hx => hs (hsmall hx)⟩

def successors [Fintype α] (A : FinNFA α σ) (B : FinNFA α τ)
    (pair : σ × Finset τ) : Finset (σ × Finset τ) :=
  Finset.univ.biUnion (fun a =>
    (A.step pair.1 a).image (fun q => (q, B.post pair.2 a)))

/-- A bounded antichain worklist, using the same smaller-subset pruning order
as the Rust inclusion engine. Only its checked output is trusted. -/
def discover [Fintype α] [LinearOrder α] [LinearOrder σ]
    (A : FinNFA α σ) (B : FinNFA α τ) :
    Nat → List (σ × Finset τ) → Certificate σ τ → Certificate σ τ
  | 0, _, cert => cert
  | _ + 1, [], cert => cert
  | fuel + 1, pair :: todo, cert =>
      if Covered cert pair.1 pair.2 then discover A B fuel todo cert
      else discover A B fuel
        (todo ++ (Finset.univ.sort (· ≤ ·)).flatMap (fun a =>
          ((A.step pair.1 a).sort (· ≤ ·)).map (fun q => (q, B.post pair.2 a))))
        (insertMinimal cert pair.1 pair.2)

/-- `true` proves inclusion; `false` means this bounded attempt is inconclusive. -/
def verifyInclusion [Fintype α] [LinearOrder α] [LinearOrder σ]
    (A : FinNFA α σ) (B : FinNFA α τ) (fuel : Nat) : Bool :=
  let initial := (A.start.sort (· ≤ ·)).map (fun q => (q, B.start))
  check A B (discover A B fuel initial ∅)

theorem verifyInclusion_sound [Fintype α] [LinearOrder α] [LinearOrder σ]
    (A : FinNFA α σ) (B : FinNFA α τ)
    (fuel : Nat) (h : verifyInclusion A B fuel = true) (word : List α) :
    A.toMachine.accepts word = true → B.toMachine.accepts word = true :=
  check_sound A B _ h word

end RegexRel.Antichain
