module

public import RegexRel.RustSourceCandidates
public import RegexRel.RustSourceLoop

@[expose] public section

/-! Ranked source selection with an explicit canonical-key renderer. Rust's
Debug encoding remains a separate obligation. -/
namespace RegexRel.RustSourceSelection
open RustAstAdapter RustSourceKey RustSourceScore RustSourceCandidates
universe u
variable {κ : Type u} [LinearOrder κ]

abbrev Ranked (scoreCap : Nat) (render : Expr → κ) (a b : Expr) : Prop :=
  exprSize scoreCap b ≤ exprSize scoreCap a ∧
    (exprSize scoreCap a = exprSize scoreCap b → render (key a) ≤ render (key b))

def rankLe (scoreCap : Nat) (render : Expr → κ) (a b : Expr) : Bool :=
  decide (Ranked scoreCap render a b)

theorem ranked_refl (scoreCap : Nat) (render : Expr → κ) (a : Expr) :
    Ranked scoreCap render a a := ⟨le_refl _, fun _ => le_refl _⟩

theorem ranked_trans (scoreCap : Nat) (render : Expr → κ) {a b c : Expr}
    (hab : Ranked scoreCap render a b) (hbc : Ranked scoreCap render b c) :
    Ranked scoreCap render a c := by
  refine ⟨le_trans hbc.1 hab.1, ?_⟩
  intro hac
  have heqAB : exprSize scoreCap a = exprSize scoreCap b := by omega
  have heqBC : exprSize scoreCap b = exprSize scoreCap c := by omega
  exact le_trans (hab.2 heqAB) (hbc.2 heqBC)

theorem ranked_total (scoreCap : Nat) (render : Expr → κ) (a b : Expr) :
    Ranked scoreCap render a b ∨ Ranked scoreCap render b a := by
  by_cases heq : exprSize scoreCap a = exprSize scoreCap b
  · rcases le_total (render (key a)) (render (key b)) with hab | hba
    · exact Or.inl ⟨by omega, fun _ => hab⟩
    · exact Or.inr ⟨by omega, fun _ => hba⟩
  · rcases le_total (exprSize scoreCap b) (exprSize scoreCap a) with hab | hba
    · exact Or.inl ⟨hab, fun h => False.elim (heq h)⟩
    · exact Or.inr ⟨hba, fun h => False.elim (heq h.symm)⟩

/-- Antisymmetry holds for canonical keys under the explicit formatter contract. -/
theorem ranked_antisymm_keys (scoreCap : Nat) (render : Expr → κ)
    (faithful : FaithfulOnKeys render) {a b : Expr}
    (hab : Ranked scoreCap render a b) (hba : Ranked scoreCap render b a) : key a = key b := by
  have heq : exprSize scoreCap a = exprSize scoreCap b := le_antisymm hba.1 hab.1
  exact faithful a b (le_antisymm (hab.2 heq) (hba.2 heq.symm))

/-- Descending saturated score, then ascending rendered canonical key. -/
def rank (scoreCap : Nat) (render : Expr → κ) (entries : List Expr) : List Expr :=
  entries.mergeSort (rankLe scoreCap render)

theorem rank_perm (scoreCap : Nat) (render : Expr → κ) (entries : List Expr) :
    (rank scoreCap render entries).Perm entries :=
  List.mergeSort_perm entries (rankLe scoreCap render)

@[simp] theorem mem_rank (scoreCap : Nat) (render : Expr → κ) (entries : List Expr) (r : Expr) :
    r ∈ rank scoreCap render entries ↔ r ∈ entries :=
  (rank_perm scoreCap render entries).mem_iff

@[simp] theorem rank_length (scoreCap : Nat) (render : Expr → κ) (entries : List Expr) :
    (rank scoreCap render entries).length = entries.length :=
  (rank_perm scoreCap render entries).length_eq

theorem rank_sorted (scoreCap : Nat) (render : Expr → κ) (entries : List Expr) :
    (rank scoreCap render entries).Pairwise (Ranked scoreCap render) := by
  simpa only [rank, rankLe, decide_eq_true_eq] using
    List.pairwise_mergeSort (le := rankLe scoreCap render)
      (fun a b c hab hbc => by
        have hab' : Ranked scoreCap render a b := by simpa only [rankLe, decide_eq_true_eq] using hab
        have hbc' : Ranked scoreCap render b c := by simpa only [rankLe, decide_eq_true_eq] using hbc
        simpa only [rankLe, decide_eq_true_eq] using ranked_trans scoreCap render hab' hbc')
      (fun a b => by
        simpa only [rankLe, Bool.or_eq_true, decide_eq_true_eq] using
          ranked_total scoreCap render a b)
      entries

theorem rank_key_nodup (scoreCap : Nat) (render : Expr → κ) (entries : List Expr)
    (hkeys : (entries.map key).Nodup) : ((rank scoreCap render entries).map key).Nodup :=
  ((rank_perm scoreCap render entries).map key).nodup_iff.mpr hkeys

/-- A unique-key map has one deterministic ranked order, independent of enumeration. -/
theorem rank_permutation (scoreCap : Nat) (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (xs ys : List Expr)
    (hkeys : (xs.map key).Nodup) (hp : xs.Perm ys) :
    rank scoreCap render xs = rank scoreCap render ys := by
  have hp' : (rank scoreCap render xs).Perm (rank scoreCap render ys) :=
    (rank_perm scoreCap render xs).trans (hp.trans (rank_perm scoreCap render ys).symm)
  apply List.Perm.eq_of_pairwise ?_ (rank_sorted scoreCap render xs)
    (rank_sorted scoreCap render ys) hp'
  intro a b ha hb hab hba
  exact List.inj_on_of_nodup_map hkeys
    ((rank_perm scoreCap render xs).subset ha)
    (hp.symm.subset ((rank_perm scoreCap render ys).subset hb))
    (ranked_antisymm_keys scoreCap render faithful hab hba)

/-- Root exclusion commutes with ranking while retaining the same source representatives. -/
theorem rank_filter (scoreCap : Nat) (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (entries : List Expr)
    (hkeys : (entries.map key).Nodup) (keep : Expr → Bool) :
    rank scoreCap render (entries.filter keep) = (rank scoreCap render entries).filter keep := by
  have hp : (rank scoreCap render (entries.filter keep)).Perm
      ((rank scoreCap render entries).filter keep) :=
    (rank_perm scoreCap render (entries.filter keep)).trans
      (List.Perm.filter keep (rank_perm scoreCap render entries).symm)
  apply List.Perm.eq_of_pairwise ?_ (rank_sorted scoreCap render (entries.filter keep))
    ((rank_sorted scoreCap render entries).filter keep) hp
  intro a b ha hb hab hba
  have ha' : a ∈ entries :=
    (List.mem_filter.mp ((rank_perm scoreCap render (entries.filter keep)).subset ha)).1
  have hb' : b ∈ entries :=
    (rank_perm scoreCap render entries).subset (List.mem_filter.mp hb).1
  exact List.inj_on_of_nodup_map hkeys ha' hb'
    (ranked_antisymm_keys scoreCap render faithful hab hba)

/-- Both the requested count and the finite scalar allocation capacity bound selection. -/
def select (scoreCap : Nat) (render : Expr → κ) (left right : Expr) (requested : Nat) : List Expr :=
  (rank scoreCap render (commonCandidates scoreCap left right)).take
    (min requested CegarAgreement.markerCapacity)

theorem select_length_le_requested (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) :
    (select scoreCap render left right requested).length ≤ requested :=
  le_trans (List.length_take_le _ _) (min_le_left _ _)

theorem select_length_le_capacity (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) :
    (select scoreCap render left right requested).length ≤ CegarAgreement.markerCapacity :=
  le_trans (List.length_take_le _ _) (min_le_right _ _)

theorem select_mem_common (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) {r : Expr}
    (h : r ∈ select scoreCap render left right requested) :
    r ∈ commonCandidates scoreCap left right :=
  (rank_perm scoreCap render (commonCandidates scoreCap left right)).subset (List.mem_of_mem_take h)

theorem select_eligible (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) {r : Expr}
    (h : r ∈ select scoreCap render left right requested) : Eligible scoreCap left right r :=
  commonCandidates_eligible scoreCap left right
    (select_mem_common scoreCap render left right requested h)

theorem select_key_nodup (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) :
    ((select scoreCap render left right requested).map key).Nodup :=
  List.Nodup.sublist (List.Sublist.map key (List.take_sublist _ _))
    (rank_key_nodup scoreCap render (commonCandidates scoreCap left right)
      (commonCandidates_key_nodup scoreCap left right))

theorem select_sorted (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) :
    (select scoreCap render left right requested).Pairwise (Ranked scoreCap render) :=
  (rank_sorted scoreCap render (commonCandidates scoreCap left right)).take

/-- Rust sorts the shared map enumeration before excluding the two root keys. -/
theorem select_eq_source_order (scoreCap : Nat) (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (left right : Expr) (requested : Nat) :
    select scoreCap render left right requested =
      ((rank scoreCap render (sharedCandidates scoreCap left right)).filter
        (rootAllowed left right)).take (min requested CegarAgreement.markerCapacity) := by
  unfold select commonCandidates
  rw [rank_filter scoreCap render faithful (sharedCandidates scoreCap left right)
    (sharedCandidates_key_nodup scoreCap left right) (rootAllowed left right)]

theorem select_first (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) {r : Expr}
    (h : r ∈ select scoreCap render left right requested) :
    ∃ before after, subexprs left = before ++ r :: after ∧ ∀ q ∈ before, key q ≠ key r :=
  commonCandidates_first scoreCap left right
    (select_mem_common scoreCap render left right requested h)

/-- When both limits admit the pool, every ranked common candidate is retained. -/
theorem select_all_when_fits (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat)
    (hrequested : (commonCandidates scoreCap left right).length ≤ requested)
    (hcapacity : (commonCandidates scoreCap left right).length ≤ CegarAgreement.markerCapacity) :
    select scoreCap render left right requested = rank scoreCap render (commonCandidates scoreCap left right) := by
  apply List.take_of_length_le
  rw [rank_length]
  exact le_min hrequested hcapacity

theorem select_key_complete_when_fits (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat)
    (hrequested : (commonCandidates scoreCap left right).length ≤ requested)
    (hcapacity : (commonCandidates scoreCap left right).length ≤ CegarAgreement.markerCapacity)
    (r : Expr) (h : Eligible scoreCap left right r) :
    ∃ representative ∈ select scoreCap render left right requested, key representative = key r := by
  obtain ⟨representative, hr, hk⟩ := commonCandidates_key_complete scoreCap left right r h
  rw [select_all_when_fits scoreCap render left right requested hrequested hcapacity]
  exact ⟨representative, (mem_rank scoreCap render _ representative).mpr hr, hk⟩

end RegexRel.RustSourceSelection
