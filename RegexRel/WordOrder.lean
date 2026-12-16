module

public import RegexRel.Core
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# Shortest-length, then lexical word order

The input alphabet has a linear order; for scalar-valued alphabets this is the
order promised by the Rust reports.  The first component is word length, so
the order counts symbols rather than bytes.  This module supplies the
algebra needed for structural minimum-word construction and complete-layer
witness selection.
-/

namespace RegexRel.WordOrder

universe u
variable {α : Type u} [LinearOrder α]

/-- Minimum symbol length, with the alphabet's lexical order breaking ties. -/
def ShortlexLE (u v : List α) : Prop :=
  u.length < v.length ∨ u.length = v.length ∧ u ≤ v

instance (u v : List α) : Decidable (ShortlexLE u v) :=
  inferInstanceAs (Decidable (u.length < v.length ∨ u.length = v.length ∧ u ≤ v))

theorem refl (u : List α) : ShortlexLE u u := Or.inr ⟨rfl, le_rfl⟩

theorem length_le {u v : List α} (h : ShortlexLE u v) : u.length ≤ v.length := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem trans {u v w : List α} (huv : ShortlexLE u v) (hvw : ShortlexLE v w) :
    ShortlexLE u w := by
  rcases huv with h | ⟨h, hlex⟩
  · exact Or.inl (lt_of_lt_of_le h (length_le hvw))
  · rcases hvw with hw | ⟨hw, hwlex⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h.trans hw, le_trans hlex hwlex⟩

theorem total (u v : List α) : ShortlexLE u v ∨ ShortlexLE v u := by
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total u v with hlex | hlex
    · exact Or.inl (Or.inr ⟨h, hlex⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hlex⟩)
  · exact Or.inr (Or.inl h)

theorem antisymm {u v : List α} (huv : ShortlexLE u v) (hvu : ShortlexLE v u) :
    u = v := by
  have hlen : u.length = v.length := Nat.le_antisymm (length_le huv) (length_le hvu)
  rcases huv with h | ⟨_, hlex⟩
  · omega
  · rcases hvu with h | ⟨_, hlex'⟩
    · omega
    · exact le_antisymm hlex hlex'

theorem nil_le (u : List α) : ShortlexLE [] u := by
  cases u with
  | nil => exact refl []
  | cons a u => exact Or.inl (by simp)

theorem singleton_iff (a b : α) : ShortlexLE [a] [b] ↔ a ≤ b := by
  simp only [ShortlexLE, List.length_singleton, lt_self_iff_false,
    true_and, false_or]
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  change (List.Lex (· < ·) [a] [b] ∨ [a] = [b]) ↔ _
  simp [List.lex_singleton_iff]

private theorem lex_append_equal_length {u v : List α}
    (h : List.Lex (· < ·) u v) (hlen : u.length = v.length) (x y : List α) :
    List.Lex (· < ·) (u ++ x) (v ++ y) := by
  revert hlen
  induction h with
  | nil => simp
  | rel h => intro _; exact List.Lex.rel h
  | cons h ih =>
      intro hlen
      apply List.Lex.cons
      exact ih (by simpa using hlen)

private theorem lex_le_append_left {u v : List α} (h : u ≤ v) (stem : List α) :
    stem ++ u ≤ stem ++ v := by
  rcases lt_or_eq_of_le h with h | rfl
  · apply le_of_lt
    exact List.Lex.append_left (· < ·) h stem
  · exact le_rfl

/-- Shortlex minima compose through concatenation, including nullable factors.
The equal-length premise needed for lexical suffix preservation follows from
the length-first comparison, rather than being assumed of all words. -/
theorem append {u v x y : List α} (huv : ShortlexLE u v) (hxy : ShortlexLE x y) :
    ShortlexLE (u ++ x) (v ++ y) := by
  rcases huv with h | ⟨h, hlex⟩
  · apply Or.inl
    have := length_le hxy
    simp only [List.length_append]
    omega
  · rcases hxy with hxy | ⟨hxy, hlexxy⟩
    · apply Or.inl
      simp only [List.length_append]
      omega
    · refine Or.inr ⟨by simp [h, hxy], ?_⟩
      rcases lt_or_eq_of_le hlex with hlt | rfl
      · exact le_of_lt (lex_append_equal_length hlt h x y)
      · exact lex_le_append_left hlexxy u

/-- Executable selection of the least of two words. -/
def choose (u v : List α) : List α := if ShortlexLE u v then u else v

theorem choose_eq_or (u v : List α) : choose u v = u ∨ choose u v = v := by
  unfold choose
  split <;> simp

theorem choose_le_left (u v : List α) : ShortlexLE (choose u v) u := by
  unfold choose
  split
  · exact refl u
  · rename_i h
    exact (total u v).resolve_left h

theorem choose_le_right (u v : List α) : ShortlexLE (choose u v) v := by
  unfold choose
  split
  · assumption
  · exact refl v

/-- A canonical witness: it belongs to the language and is its shortlex least word. -/
def IsMinimum (L : Language α) (word : List α) : Prop :=
  word ∈ L ∧ ∀ other ∈ L, ShortlexLE word other

theorem IsMinimum.unique {L : Language α} {u v : List α}
    (hu : IsMinimum L u) (hv : IsMinimum L v) : u = v :=
  antisymm (hu.2 v hv.1) (hv.2 u hu.1)

theorem minimum_epsilon : IsMinimum (1 : Language α) [] := by
  refine ⟨by simp, ?_⟩
  intro w _
  exact nil_le w

theorem minimum_star (L : Language α) : IsMinimum (KStar.kstar L) [] :=
  ⟨Language.nil_mem_kstar L, fun w _ => nil_le w⟩

theorem minimum_concat {L K : Language α} {u v : List α}
    (hu : IsMinimum L u) (hv : IsMinimum K v) : IsMinimum (L * K) (u ++ v) := by
  refine ⟨Language.mem_mul.mpr ⟨u, hu.1, v, hv.1, rfl⟩, ?_⟩
  intro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
  exact append (hu.2 x hx) (hv.2 y hy)

theorem minimum_union {L K : Language α} {u v : List α}
    (hu : IsMinimum L u) (hv : IsMinimum K v) :
    IsMinimum (L + K) (choose u v) := by
  constructor
  · rcases choose_eq_or u v with h | h
    · rw [h]
      exact Or.inl hu.1
    · rw [h]
      exact Or.inr hv.1
  · intro w hw
    rcases hw with hw | hw
    · exact trans (choose_le_left u v) (hu.2 w hw)
    · exact trans (choose_le_right u v) (hv.2 w hw)

end RegexRel.WordOrder
