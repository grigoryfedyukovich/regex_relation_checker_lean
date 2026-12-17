module

public import RegexRel.RustResidualAlgebra

@[expose] public section

namespace RegexRel.RustResidualCache

open RustResidualAlgebra

private def rangeKey (ranges : List Interval) : List Nat :=
  ranges.flatMap (fun i => [i.lo, i.hi])

private theorem ranges_cancel (a b : List Interval) (u v : List Nat)
    (count : a.length = b.length) (wire : rangeKey a ++ u = rangeKey b ++ v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact ⟨rfl, wire⟩
      | cons => simp at count
  | cons a as ih =>
      cases b with
      | nil => simp at count
      | cons b bs =>
          simp only [rangeKey, List.flatMap_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at wire
          obtain ⟨lo, hi, tail⟩ := wire
          have same : a = b := by cases a; cases b; simp_all
          have rest := ih bs (Nat.succ.inj count) tail
          exact ⟨congrArg₂ List.cons same rest.1, rest.2⟩

private theorem key_cancel (a : Reg) :
    ∀ b u v, a.orderKey ++ u = b.orderKey ++ v → a = b ∧ u = v := by
  refine Reg.rec
    (motive_1 := fun a =>
      ∀ b u v, a.orderKey ++ u = b.orderKey ++ v → a = b ∧ u = v)
    (motive_2 := fun as =>
      ∀ bs u v, as.length = bs.length →
        as.flatMap Reg.orderKey ++ u = bs.flatMap Reg.orderKey ++ v → as = bs ∧ u = v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro b u v h
    cases b <;> simp [Reg.orderKey] at h
    exact ⟨rfl, h⟩
  · intro b u v h
    cases b <;> simp [Reg.orderKey] at h
    exact ⟨rfl, h⟩
  · intro ranges b u v h
    cases b <;> simp [Reg.orderKey] at h
    obtain ⟨rfl, same⟩ := ranges_cancel _ _ u v h.1 h.2
    exact ⟨rfl, same⟩
  · intro as ih b u v h
    cases b <;> simp [Reg.orderKey] at h
    obtain ⟨rfl, same⟩ := ih _ u v h.1 h.2
    exact ⟨rfl, same⟩
  · intro as ih b u v h
    cases b <;> simp [Reg.orderKey] at h
    obtain ⟨rfl, same⟩ := ih _ u v h.1 h.2
    exact ⟨rfl, same⟩
  · intro a ih b u v h
    cases b <;> simp [Reg.orderKey] at h
    obtain ⟨rfl, same⟩ := ih _ u v h
    exact ⟨rfl, same⟩
  · intro bs u v count wire
    cases bs with
    | nil => exact ⟨rfl, wire⟩
    | cons => simp at count
  · intro a as ih it bs u v count wire
    cases bs with
    | nil => simp at count
    | cons b bs =>
        simp only [List.flatMap_cons, List.append_assoc] at wire
        obtain ⟨rfl, tail⟩ := ih b _ _ wire
        obtain ⟨rfl, rest⟩ := it bs u v (Nat.succ.inj count) tail
        exact ⟨rfl, rest⟩

theorem key_injective : Function.Injective Reg.orderKey := by
  intro a b h
  exact (key_cancel a b [] [] (by simpa only [List.append_nil] using h)).1

/-- No two different residuals can be compared by accidentally comparing
the following sibling. Each key consumes its own complete subtree. -/
theorem orderKey_prefix_free {a b : Reg} (u : List Nat)
    (h : a.orderKey ++ u = b.orderKey) : a = b ∧ u = [] :=
  key_cancel a b u [] (by simpa only [List.append_nil] using h)

theorem ordered_antisymm {a b : Reg} (ab : a.ordered b = true) (ba : b.ordered a = true) :
    a = b := by
  apply key_injective
  simp only [Reg.ordered, decide_eq_true_eq] at ab ba
  exact List.le_antisymm ab ba

theorem ordered_eq_iff (a b : Reg) :
    (a.ordered b && b.ordered a) = true ↔ a = b := by
  simp only [Bool.and_eq_true]
  constructor
  · exact fun h => ordered_antisymm h.1 h.2
  · rintro rfl
    have self : a.ordered a = true := by
      simp only [Reg.ordered, decide_eq_true_eq]
      exact List.le_refl a.orderKey
    exact ⟨self, self⟩

def less (a b : Reg) : Prop := List.Lex (· < ·) a.orderKey b.orderKey

private theorem lex_extend {a b : List Nat} (h : List.Lex (· < ·) a b)
    (noPrefix : ∀ rest, a ++ rest ≠ b) (u v : List Nat) :
    List.Lex (· < ·) (a ++ u) (b ++ v) := by
  induction h with
  | nil => exact False.elim (noPrefix _ rfl)
  | rel h => exact List.Lex.rel h
  | cons h ih =>
      apply List.Lex.cons
      apply ih
      intro s same
      exact noPrefix s (congrArg (List.cons _) same)

private theorem key_less_extend {a b : Reg} (h : less a b) (u v : List Nat) :
    List.Lex (· < ·) (a.orderKey ++ u) (b.orderKey ++ v) := by
  apply lex_extend h
  intro rest hwire
  obtain ⟨rfl, _⟩ := orderKey_prefix_free rest hwire
  exact (List.lt_irrefl _) h

private theorem lex_same_append (p u v : List Nat) :
    List.Lex (· < ·) (p ++ u) (p ++ v) ↔ List.Lex (· < ·) u v := by
  induction p with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.cons_append, List.cons_lex_cons_iff, Nat.lt_irrefl,
        false_or, true_and, ih]

private theorem lex_keys (as bs : List Reg) :
    List.Lex (· < ·) (as.flatMap Reg.orderKey) (bs.flatMap Reg.orderKey) ↔
      List.Lex less as bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => simp
      | cons b bs =>
          constructor
          · intro _; exact List.Lex.nil
          · intro _
            cases b <;> simp only [List.flatMap_cons, List.flatMap_nil, Reg.orderKey, List.cons_append] <;> exact List.Lex.nil
  | cons a as ih =>
      cases bs with
      | nil => simp
      | cons b bs =>
        simp only [List.flatMap_cons, List.cons_lex_cons_iff]
        rcases lt_trichotomy a.orderKey b.orderKey with ab | same | ba
        · exact iff_of_true (key_less_extend ab _ _) (Or.inl ab)
        · obtain rfl := key_injective same
          have ir : ¬ less a a := List.lt_irrefl _
          simp only [ir, false_or, true_and]
          exact (lex_same_append _ _ _).trans (ih bs)
        · have ne : a ≠ b := fun e => (List.lt_irrefl _) (e ▸ ba)
          exact iff_of_false
            (fun h => (List.lt_asymm h) (key_less_extend ba _ _))
            (fun h => h.elim (fun ab => List.lt_asymm ab ba) (fun eq => ne eq.1))

/-- Length comparison precedes child comparison for both n-ary kinds.
Prefix-freeness licenses comparing whole encoded child vectors. -/
theorem concat_order (as bs : List Reg) :
    less (.concat as) (.concat bs) ↔
      as.length < bs.length ∨ as.length = bs.length ∧ List.Lex less as bs := by
  unfold less
  simp only [Reg.orderKey, List.cons_lex_cons_iff, Nat.lt_irrefl, false_or, true_and]
  rw [lex_keys]
  rfl

theorem alt_order (as bs : List Reg) :
    less (.alt as) (.alt bs) ↔
      as.length < bs.length ∨ as.length = bs.length ∧ List.Lex less as bs := by
  unfold less
  simp only [Reg.orderKey, List.cons_lex_cons_iff, Nat.lt_irrefl, false_or, true_and]
  rw [lex_keys]
  rfl

def rangeLess (a b : Interval) : Prop := a.lo < b.lo ∨ a.lo = b.lo ∧ a.hi < b.hi

private theorem lex_ranges (as bs : List Interval) :
    List.Lex (· < ·) (rangeKey as) (rangeKey bs) ↔ List.Lex rangeLess as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [rangeKey]
  | cons a as ih =>
      cases bs with
      | nil => simp [rangeKey]
      | cons b bs =>
          have pairEq : a.lo = b.lo ∧ a.hi = b.hi ↔ a = b := by
            cases a
            cases b
            simp
          simp only [rangeKey, List.flatMap_cons, List.cons_append, List.nil_append,
            List.cons_lex_cons_iff, rangeLess]
          have suffix : List.Lex (· < ·) (rangeKey as) (rangeKey bs) ↔
              List.Lex rangeLess as bs := ih bs
          simp only [rangeKey] at suffix
          rw [suffix, ← pairEq]
          tauto

theorem atom_order (as bs : List Interval) :
    less (.atom as) (.atom bs) ↔
      as.length < bs.length ∨ as.length = bs.length ∧ List.Lex rangeLess as bs := by
  unfold less
  simp only [Reg.orderKey, List.cons_lex_cons_iff, Nat.lt_irrefl, false_or, true_and]
  exact or_congr Iff.rfl (and_congr_right (fun _ => lex_ranges as bs))

theorem star_order (a b : Reg) : less (.star a) (.star b) ↔ less a b := by
  simp [less, Reg.orderKey, List.cons_lex_cons_iff]

/-- A sorted, duplicate-free vector is determined by its membership. -/
theorem sorted_unique (a b : List Reg)
    (na : a.Nodup) (nb : b.Nodup)
    (sa : a.Pairwise (fun x y => x.ordered y = true))
    (sb : b.Pairwise (fun x y => x.ordered y = true))
    (members : ∀ r, r ∈ a ↔ r ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons b bs => have bad := (members b).mpr List.mem_cons_self; cases bad
  | cons a as ih =>
      cases b with
      | nil => have bad := (members a).mp List.mem_cons_self; cases bad
      | cons b bs =>
          have am := (members a).mp List.mem_cons_self
          have bm := (members b).mpr List.mem_cons_self
          have same : a = b := by
            rcases List.mem_cons.mp am with h | h
            · exact h
            rcases List.mem_cons.mp bm with e | e
            · exact e.symm
            exact ordered_antisymm ((List.pairwise_cons.mp sa).1 b e)
              ((List.pairwise_cons.mp sb).1 a h)
          subst b
          congr 1
          apply ih bs (List.nodup_cons.mp na).2 (List.nodup_cons.mp nb).2
            (List.pairwise_cons.mp sa).2 (List.pairwise_cons.mp sb).2
          intro r
          constructor
          · intro ht
            rcases List.mem_cons.mp ((members r).mp (List.mem_cons_of_mem _ ht)) with rfl | out
            · exact False.elim ((List.nodup_cons.mp na).1 ht)
            · exact out
          · intro ht
            rcases List.mem_cons.mp ((members r).mpr (List.mem_cons_of_mem _ ht)) with rfl | out
            · exact False.elim ((List.nodup_cons.mp nb).1 ht)
            · exact out

theorem canonical_alt_unique (a b : List Reg)
    (h : ∀ r, r ∈ Reg.flattenAlt a ↔ r ∈ Reg.flattenAlt b) :
    Reg.canonicalAlt a = Reg.canonicalAlt b :=
  sorted_unique _ _ (Reg.canonicalAlt_nodup a) (Reg.canonicalAlt_nodup b)
    (Reg.canonicalAlt_sorted a) (Reg.canonicalAlt_sorted b)
    (fun r => (Reg.canonicalAlt_mem r a).trans ((h r).trans (Reg.canonicalAlt_mem r b).symm))

/-- The numeric hash is a bucket selector. Deterministic mixing ensures equal
keys hash identically regardless of the implementation's collision rate. -/
def residualHash (mix : List Nat → UInt64) (r : Reg) : UInt64 := mix r.orderKey

theorem hash_congr (mix : List Nat → UInt64) {a b : Reg} (h : a.same b = true) :
    residualHash mix a = residualHash mix b :=
  congrArg (residualHash mix) ((Reg.same_iff a b).mp h)

structure Entry (K V : Type) where
  bucket : UInt64
  key : K
  value : V

def lookup [DecidableEq K] (hash : K → UInt64) (key : K) :
    List (Entry K V) → Option V
  | [] => none
  | row :: tail =>
      if row.bucket = hash key ∧ row.key = key then some row.value
      else lookup hash key tail

def Valid (hash : K → UInt64) (run : K → V) (cache : List (Entry K V)) : Prop :=
  ∀ e ∈ cache, e.bucket = hash e.key ∧ e.value = run e.key

theorem lookup_sound [DecidableEq K] (hash : K → UInt64) (run : K → V)
    (key : K) (cache : List (Entry K V)) (ok : Valid hash run cache)
    (v : V) (found : lookup hash key cache = some v) : v = run key := by
  induction cache with
  | nil => simp [lookup] at found
  | cons entry tail ih =>
      by_cases hit : entry.bucket = hash key ∧ entry.key = key
      · have value := (ok entry List.mem_cons_self).2
        simp only [lookup, ite_eq_left hit, Option.some.injEq] at found
        exact found.symm.trans (value.trans (congrArg run hit.2))
      · exact ih (fun e he => ok e (List.mem_cons_of_mem _ he))
          (by simpa only [lookup, ite_eq_right hit] using found)

def memo [DecidableEq K] (hash : K → UInt64) (run : K → V)
    (key : K) (cache : List (Entry K V)) : V × List (Entry K V) :=
  match lookup hash key cache with
  | some value => (value, cache)
  | none => (run key, ⟨hash key, key, run key⟩ :: cache)

theorem cache_transparency [DecidableEq K] (hash : K → UInt64) (run : K → V)
    (key : K) (cache : List (Entry K V)) (ok : Valid hash run cache) :
    (memo hash run key cache).1 = run key ∧ Valid hash run (memo hash run key cache).2 := by
  cases e : lookup hash key cache with
  | some value =>
      simpa only [memo, e] using And.intro (lookup_sound hash run key cache ok value e) ok
  | none =>
      simp only [memo, e, true_and]
      intro row h
      rcases List.mem_cons.mp h with rfl | inCache
      · exact ⟨rfl, rfl⟩
      · exact ok row inCache

/-- A reference token may accelerate equality only where that token identifies
one structural value. Distinct tokens can still denote the same residual. -/
def equalWithReference (x y : Nat × Reg) : Bool :=
  decide (x.1 = y.1) || x.2.same y.2

theorem reference_fast_path (x y : Nat × Reg) (coherent : x.1 = y.1 → x.2 = y.2) :
    equalWithReference x y = true ↔ x.2 = y.2 := by
  simp only [equalWithReference, Bool.or_eq_true, decide_eq_true_eq, Reg.same_iff]
  exact ⟨fun h => h.elim coherent id, Or.inr⟩

example : lookup (fun _ : Nat => 0) 2 [⟨0, 1, 10⟩, ⟨0, 2, 20⟩] = some 20 := by decide

end RegexRel.RustResidualCache
