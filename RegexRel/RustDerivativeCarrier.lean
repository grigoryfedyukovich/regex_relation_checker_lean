module

public import RegexRel.RustResidualFrontier
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace RegexRel.RustDerivativeCarrier

open RustResidualAlgebra RustResidualFrontier

def summands : Reg → List Reg
  | .null => []
  | .alt rs => rs
  | r => [r]

theorem flattenAlt_summands (rs : List Reg) :
    Reg.flattenAlt rs = rs.flatMap summands := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [Reg.flattenAlt, summands, ih]

theorem summands_mkAlt (r : Reg) (rs : List Reg)
    (h : ∀ q ∈ rs, q.Normal) :
    r ∈ summands (Reg.mkAlt rs) ↔ ∃ q ∈ rs, r ∈ summands q := by
  have s : r ∈ Reg.canonicalAlt rs ↔ ∃ q ∈ rs, r ∈ summands q := by
    rw [Reg.canonicalAlt_mem, flattenAlt_summands, List.mem_flatMap]
  rw [← s]
  cases eq : Reg.canonicalAlt rs with
  | nil => simp [Reg.mkAlt, eq, summands]
  | cons q rest =>
      cases rest with
      | nil =>
        have inFlat : q ∈ Reg.flattenAlt rs := (Reg.canonicalAlt_mem q rs).mp
          (by simp [eq])
        rw [flattenAlt_summands, List.mem_flatMap] at inFlat
        obtain ⟨t, ht, inT⟩ := inFlat
        have item : q.AltItem := by
          cases ht' : t with
          | null => simp [ht', summands] at inT
          | eps | atom | concat | star =>
              have same : q = t := by simpa [ht', summands] using inT
              rw [same, ht']
              trivial
          | alt ts =>
              have n := h t ht
              rw [ht'] at n
              simp only [ht', summands] at inT
              cases n with
              | alt _ _ _ _ parts => exact parts q inT
        cases q <;> simp [Reg.AltItem] at item
        all_goals simp [Reg.mkAlt, eq, summands]
      | cons t rest => simp [Reg.mkAlt, eq, summands]

private theorem flattenAlt_items (rs : List Reg) (h : ∀ r ∈ rs, r.AltItem) :
    Reg.flattenAlt rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have here := h r List.mem_cons_self
      have tail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      cases r <;> simp [Reg.AltItem] at here
      all_goals simp [Reg.flattenAlt, tail]

theorem canonical_items (rs : List Reg) (nd : rs.Nodup)
    (sorted : rs.Pairwise (fun a b => a.ordered b = true)) (top : ∀ r ∈ rs, r.AltItem) :
    Reg.canonicalAlt rs = rs := by
  apply RustResidualCache.sorted_unique _ _ (Reg.canonicalAlt_nodup rs) nd
    (Reg.canonicalAlt_sorted rs) sorted
  intro r
  rw [Reg.canonicalAlt_mem, flattenAlt_items rs top]

private theorem mkAlt_single (r : Reg) (item : r.AltItem) : Reg.mkAlt [r] = r := by
  simp only [Reg.mkAlt, canonical_items [r] (by simp) (by simp)
    (fun t ht => (List.mem_singleton.mp ht).symm ▸ item)]

theorem recover (r : Reg) (h : r.Normal) :
    Reg.mkAlt (summands r) = r := by
  cases h with
  | null => simp [summands, Reg.mkAlt, Reg.canonicalAlt, Reg.flattenAlt]
  | eps | atom | concat | star => exact mkAlt_single _ trivial
  | @alt rs len nd sorted hn top =>
      have can := canonical_items rs nd sorted top
      cases rs with
      | nil => simp at len
      | cons r rest =>
          cases rest with
          | nil => simp at len
          | cons s rest => simp only [summands, Reg.mkAlt, can]

theorem normal_summands (r : Reg) (h : r.Normal) :
    ∀ t ∈ summands r, t.Normal := by
  intro t ht
  cases r with
  | null => cases ht
  | eps | atom | star | concat =>
      exact (List.mem_singleton.mp ht).symm ▸ h
  | alt =>
      cases h with | alt _ _ _ good _ => exact good t ht

def pack : List Reg → Reg
  | [] => .eps
  | [r] => r
  | r :: s :: rs => .concat (r :: s :: rs)

def factors : Reg → List Reg
  | .eps => []
  | .concat rs => rs
  | r => [r]

def Clean (rs : List Reg) : Prop := ∀ r ∈ rs, r.Normal ∧ r.ConcatItem

theorem clean_append {rs ts : List Reg} (h : Clean rs) (k : Clean ts) : Clean (rs ++ ts) :=
  fun r hr => (List.mem_append.mp hr).elim (h r) (k r)

theorem clean_cons {r : Reg} {rs : List Reg} (h : Clean (r :: rs)) :
    (r.Normal ∧ r.ConcatItem) ∧ Clean rs :=
  ⟨h r List.mem_cons_self, fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

theorem factors_clean (r : Reg) (h : r.Normal) (live : r ≠ .null) : Clean (factors r) := by
  intro t ht
  cases r with
  | null => exact False.elim (live rfl)
  | eps => cases ht
  | concat =>
      cases h with
      | concat _ good item => exact ⟨good t ht, item t ht⟩
  | atom | alt | star =>
      exact (List.mem_singleton.mp ht).symm ▸ ⟨h, trivial⟩

theorem mkConcat_clean (rs : List Reg) (h : Clean rs) :
    Reg.mkConcat rs = pack rs := by
  simp only [Reg.mkConcat, flatten_concat_items rs (fun r hr => (h r hr).2)]
  cases rs with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

theorem pack_normal (rs : List Reg) (h : Clean rs) : (pack rs).Normal := by
  rw [← mkConcat_clean rs h]
  exact Reg.mkConcat_normal rs (fun r hr => (h r hr).1)

theorem pack_factors (r : Reg) (h : r.Normal) : pack (factors r) = r := by
  cases r with
  | null | eps | atom | star | alt => rfl
  | concat rs =>
      cases h with
      | concat wide _ _ =>
          cases rs with
          | nil => simp at wide
          | cons a rs =>
              cases rs with
              | nil => simp at wide
              | cons => rfl

theorem factors_pack (rs : List Reg) (h : Clean rs) :
    factors (pack rs) = rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      cases rs with
      | nil =>
          have item := (clean_cons h).1.2
          cases r <;> simp [Reg.ConcatItem] at item
          all_goals rfl
      | cons => rfl

theorem pack_live (rs : List Reg) (h : Clean rs) : pack rs ≠ .null := by
  cases rs with
  | nil => intro e; cases e
  | cons r rs =>
      cases rs with
      | nil =>
          have item := (clean_cons h).1.2
          intro e
          change r = Reg.null at e
          exact (e ▸ item : Reg.null.ConcatItem)
      | cons => intro e; cases e

theorem prepend_flat (r : Reg) (rs : List Reg) (h : Clean rs) :
    Reg.flattenConcat (r :: rs) =
      if r = .null then none else some (factors r ++ rs) := by
  have rest := flatten_concat_items rs (fun r hr => (h r hr).2)
  cases r <;> simp [Reg.flattenConcat, factors, rest]

theorem prepend_pack (r : Reg) (rs : List Reg) (h : Clean rs) (live : r ≠ .null) :
    Reg.mkConcat (r :: rs) = pack (factors r ++ rs) := by
  rw [Reg.mkConcat, prepend_flat r rs h, ite_eq_right live]
  cases factors r ++ rs with
  | nil => rfl
  | cons a tail => cases tail <;> rfl

def thenReg (r t : Reg) : Reg := Reg.mkConcat [r,t]

theorem then_flat (r t : Reg) (liveR : r ≠ .null) (liveT : t ≠ .null) :
    thenReg r t = pack (factors r ++ factors t) := by
  have flat : Reg.flattenConcat [r,t] = some (factors r ++ factors t) := by
    cases r <;> cases t <;> simp_all [factors, Reg.flattenConcat]
  simp only [thenReg, Reg.mkConcat, flat]
  cases factors r ++ factors t with
  | nil => rfl
  | cons a tail => cases tail <;> rfl

theorem then_null_left (r : Reg) : thenReg .null r = .null := rfl

theorem then_null_right (r : Reg) : thenReg r .null = .null := by
  cases r <;> rfl

theorem then_eps_right (r : Reg) (h : r.Normal) : thenReg r .eps = r := by
  by_cases e : r = .null
  · subst r; rfl
  · rw [then_flat r .eps e (by intro h; cases h), factors, List.append_nil, pack_factors r h]

theorem then_eps_left (r : Reg) (h : r.Normal) : thenReg .eps r = r := by
  by_cases e : r = .null
  · subst r; rfl
  · rw [then_flat .eps r (by intro h; cases h) e, factors, List.nil_append, pack_factors r h]

theorem then_pack_append (r : Reg) (h : r.Normal) (xs ys : List Reg)
    (hx : Clean xs) (hy : Clean ys) :
    thenReg (thenReg r (pack xs)) (pack ys) = thenReg r (pack (xs ++ ys)) := by
  by_cases e : r = .null
  · subst r; rfl
  · rw [then_flat r (pack xs) e (pack_live xs hx), factors_pack xs hx]
    have hfx := clean_append (factors_clean r h e) hx
    rw [then_flat _ _ (pack_live _ hfx) (pack_live _ hy), then_flat _ _ e (pack_live _ (clean_append hx hy)),
      factors_pack _ hfx, factors_pack _ hy, factors_pack _ (clean_append hx hy), List.append_assoc]

theorem then_normal {r t : Reg} (hr : r.Normal) (ht : t.Normal) :
    (thenReg r t).Normal := by
  apply Reg.mkConcat_normal
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact h.symm ▸ hr
  · exact (List.mem_singleton.mp h).symm ▸ ht

theorem then_pack (r : Reg) (rs : List Reg) (h : Clean (r :: rs)) :
    thenReg r (pack rs) = pack (r :: rs) := by
  obtain ⟨⟨nr, item⟩, tail⟩ := clean_cons h
  have live : r ≠ .null := fun e => (e ▸ item : Reg.null.ConcatItem)
  have f : factors r = [r] := by
    cases r <;> simp [Reg.ConcatItem] at item
    all_goals rfl
  rw [then_flat _ _ live (pack_live _ tail), factors_pack _ tail, f]
  rfl

/-- One retained grouping for each source peel, including the grouping of
the final child's entire derivative. -/
def pieces (c : Scalar) : List Reg → List Reg
  | [] => []
  | r :: rs => thenReg (derive c r) (pack rs) ::
      if nullable r then pieces c rs else []

theorem pieces_normal (c : Scalar) (rs : List Reg) (h : Clean rs) :
    ∀ p ∈ pieces c rs, p.Normal := by
  induction rs with
  | nil => intro p hp; cases hp
  | cons r rs ih =>
      obtain ⟨⟨nr, _⟩, tail⟩ := clean_cons h
      intro p hp
      simp only [pieces, List.mem_cons] at hp
      rcases hp with e | rest
      · exact e.symm ▸ then_normal (derive_normal _ r nr) (pack_normal _ tail)
      · by_cases b : nullable r = true
        · exact ih tail p (by simpa only [ite_eq_left b] using rest)
        · simp [b] at rest

theorem summands_derive_pack (c : Scalar) (rs : List Reg) (h : Clean rs) (p : Reg) :
    p ∈ summands (derive c (pack rs)) ↔ ∃ q ∈ pieces c rs, p ∈ summands q := by
  induction rs with
  | nil => simp [pack, derive, deriveWith, summands, pieces]
  | cons r rs ih =>
      obtain ⟨⟨nr, _⟩, tail⟩ := clean_cons h
      have dn : (derive c r).Normal := derive_normal _ r nr
      cases rs with
      | nil => simp [pack, pieces, then_eps_right _ dn]
      | cons s rs =>
          simp only [pack]
          rw [concat_exact_recurrence c r (s :: rs) (fun q hq => (tail q hq).2)]
          rw [mkConcat_clean _ tail]
          change p ∈ summands (if nullable r then
            Reg.mkAlt [thenReg (derive c r) (pack (s :: rs)), derive c (pack (s :: rs))]
            else thenReg (derive c r) (pack (s :: rs))) ↔ _
          by_cases b : nullable r = true
          · simp only [ite_eq_left b]
            rw [summands_mkAlt p _ (by
              intro q hq
              rcases List.mem_cons.mp hq with e | e
              · exact e.symm ▸ then_normal dn (pack_normal _ tail)
              · exact (List.mem_singleton.mp e).symm ▸
                  derive_normal _ _ (pack_normal _ tail))]
            simp only [pieces]
            simp only [ite_eq_left b]
            change (∃ q, q ∈ [thenReg (derive c r) (pack (s :: rs)), derive c (pack (s :: rs))] ∧
                  p ∈ summands q) ↔
              ∃ q, q ∈ thenReg (derive c r) (pack (s :: rs)) :: pieces c (s :: rs) ∧
                  p ∈ summands q
            constructor
            · rintro ⟨q, hq, hp⟩
              rcases List.mem_cons.mp hq with eq | hq
              · exact ⟨q, List.mem_cons.mpr (Or.inl eq), hp⟩
              · obtain rfl := List.mem_singleton.mp hq
                obtain ⟨x, hx, hxp⟩ := (ih tail).mp hp
                exact ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
            · rintro ⟨q, hq, hp⟩
              rcases List.mem_cons.mp hq with eq | hq
              · exact ⟨q, List.mem_cons.mpr (Or.inl eq), hp⟩
              · exact ⟨derive c (pack (s :: rs)), List.mem_cons_of_mem _ List.mem_cons_self,
                  (ih tail).mpr ⟨q,hq,hp⟩⟩
          · simp [pieces, b]

theorem pieces_append (c : Scalar) (xs ys : List Reg) (hx : Clean xs) (hy : Clean ys)
    (q : Reg) (hq : q ∈ pieces c (xs ++ ys)) :
    (∃ p ∈ pieces c xs, q = thenReg p (pack ys)) ∨ q ∈ pieces c ys := by
  induction xs with
  | nil => exact Or.inr hq
  | cons r xs ih =>
      obtain ⟨⟨nr, _⟩, tail⟩ := clean_cons hx
      simp only [List.cons_append, pieces] at hq
      rcases List.mem_cons.mp hq with first | rest
      · exact Or.inl ⟨thenReg (derive c r) (pack xs), List.mem_cons_self,
          first.trans (then_pack_append (derive c r) (derive_normal _ r nr) xs ys tail hy).symm⟩
      · by_cases b : nullable r = true
        · have hm : q ∈ pieces c (xs ++ ys) := by simpa only [ite_eq_left b] using rest
          rcases ih tail hm with ⟨p, hp, eq⟩ | hy
          · exact Or.inl ⟨p, List.mem_cons_of_mem _ (by simpa only [ite_eq_left b] using hp), eq⟩
          · exact Or.inr hy
        · simp [b] at rest

/-- Top-level alternatives can be collected as a set. Concatenation operands
are kept as entire residual values, including their internal alternations. -/
def Covered (basis : Finset Reg) (r : Reg) : Prop :=
  r.Normal ∧ ∀ q ∈ summands r, q ∈ basis

def Closed (basis : Finset Reg) : Prop :=
  ∀ c r, Covered basis r → Covered basis (derive c r)

theorem enlarge {a b : Finset Reg} (h : a ⊆ b) {r : Reg} (hr : Covered a r) :
    Covered b r := ⟨hr.1, fun q hq => h (hr.2 q hq)⟩

theorem cover_summand_set (r : Reg) (h : r.Normal) : Covered (summands r).toFinset r :=
  ⟨h, fun _ hq => List.mem_toFinset.mpr hq⟩

theorem cover_mkAlt (basis : Finset Reg) (rs : List Reg)
    (h : ∀ r ∈ rs, Covered basis r) : Covered basis (Reg.mkAlt rs) := by
  have hn := fun r hr => (h r hr).1
  refine ⟨Reg.mkAlt_normal rs hn, ?_⟩
  intro a ha
  obtain ⟨r, hr, inR⟩ := (summands_mkAlt a rs hn).mp ha
  exact (h r hr).2 a inR

theorem summand_derivative (c : Scalar) (r q : Reg) (hn : r.Normal)
    (hq : q ∈ summands r) :
    ∀ a ∈ summands (derive c q), a ∈ summands (derive c r) := by
  intro a ha
  cases r with
  | null => cases hq
  | eps | atom | concat | star => exact (List.mem_singleton.mp hq) ▸ ha
  | alt rs =>
      have hn' : ∀ q ∈ rs, q.Normal := by
        cases hn with | alt _ _ _ h _ => exact h
      simp only [derive, deriveWith]
      apply (summands_mkAlt _ _ (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact derive_normal _ u (hn' u hu))).mpr
      exact ⟨derive c q, List.mem_map.mpr ⟨q,hq,rfl⟩, ha⟩

theorem closes_of_summands (basis : Finset Reg)
    (h : ∀ c r, r ∈ basis → r.Normal → Covered basis (derive c r)) :
    Closed basis := by
  intro c r hr
  cases r with
  | null =>
      simp only [derive, deriveWith]
      exact ⟨Reg.Normal.null, fun _ hq => by cases hq⟩
  | eps | atom | concat | star => exact h c _ (hr.2 _ List.mem_cons_self) hr.1
  | alt rs =>
      simp only [derive, deriveWith]
      apply cover_mkAlt
      intro d hd
      obtain ⟨r, rr, rfl⟩ := List.mem_map.mp hd
      exact h c r (hr.2 r rr) (normal_summands (.alt rs) hr.1 r rr)

/-- Power set of the branch basis, followed by canonical reconstruction. -/
noncomputable def candidates (basis : Finset Reg) : Finset Reg :=
  basis.powerset.image (fun ts => Reg.mkAlt ts.toList)

theorem covered_candidate {basis : Finset Reg} {r : Reg} (h : Covered basis r) :
    r ∈ candidates basis := by
  apply Finset.mem_image.mpr
  have sub : (summands r).toFinset ⊆ basis :=
    fun q hq => h.2 q (List.mem_toFinset.mp hq)
  refine ⟨(summands r).toFinset, Finset.mem_powerset.mpr sub, ?_⟩
  have canonical : Reg.canonicalAlt (summands r).toFinset.toList = Reg.canonicalAlt (summands r) := by
    apply RustResidualCache.canonical_alt_unique
    intro a
    simp only [flattenAlt_summands, List.mem_flatMap, Finset.mem_toList, List.mem_toFinset]
  unfold Reg.mkAlt
  rw [canonical]
  exact recover r h.1

/-- Keep precisely the normalized residuals whose immediate summands are in
the finite basis. Membership and the cardinality bound are independent of
the number of Unicode scalars used by the caller. -/
noncomputable def carrier (basis : Finset Reg) : Finset Reg := by
  classical
  exact (candidates basis).filter (Covered basis)

theorem carrier_iff (basis : Finset Reg) (r : Reg) : r ∈ carrier basis ↔ Covered basis r := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨covered_candidate h,h⟩⟩

theorem carrier_card (basis : Finset Reg) : (carrier basis).card ≤ 2 ^ basis.card := by
  classical
  calc
    (carrier basis).card ≤ (candidates basis).card := Finset.card_filter_le _ _
    _ ≤ basis.powerset.card := Finset.card_image_le
    _ = _ := Finset.card_powerset _

/-- Possible new top-level summands after retaining one whole left residual
under a fixed syntax suffix. This finite set preserves the nested alternation
inside that prefix. -/
noncomputable def continuations (basis : Finset Reg) (tail : Reg) : Finset Reg :=
  (carrier basis).biUnion (fun r => (summands (thenReg r tail)).toFinset)

theorem cont_cover {basis : Finset Reg} {r t : Reg} (hr : Covered basis r) (ht : t.Normal) :
    Covered (continuations basis t) (thenReg r t) :=
  ⟨then_normal hr.1 ht, fun _ ha => Finset.mem_biUnion.mpr
    ⟨r, (carrier_iff basis r).mpr hr, List.mem_toFinset.mpr ha⟩⟩

theorem then_step (base out : Finset Reg) (c : Scalar) (r t : Reg)
    (hr : r.Normal) (ht : t.Normal)
    (quotient : Covered base (derive c r))
    (other : Covered out (derive c t))
    (insert : ∀ p, Covered base p → Covered out (thenReg p t)) :
    Covered out (derive c (thenReg r t)) := by
  have nn : (derive c (thenReg r t)).Normal := derive_normal _ _ (then_normal hr ht)
  refine ⟨nn, ?_⟩
  intro a ha
  by_cases zr : r = .null
  · subst r
    simp [then_null_left, derive, deriveWith, summands] at ha
  by_cases zt : t = .null
  · subst t
    simp [then_null_right, derive, deriveWith, summands] at ha
  let xs := factors r
  let ys := factors t
  have hx : Clean xs := factors_clean r hr zr
  have hy : Clean ys := factors_clean t ht zt
  have eqR : pack xs = r := pack_factors r hr
  have eqT : pack ys = t := pack_factors t ht
  rw [then_flat r t zr zt] at ha
  obtain ⟨q,hq,haq⟩ := (summands_derive_pack c (xs ++ ys) (clean_append hx hy) a).mp ha
  rcases pieces_append c xs ys hx hy q hq with ⟨p,hp,eq⟩ | hp
  · have pCovered : Covered base p := by
      refine ⟨pieces_normal c xs hx p hp, ?_⟩
      intro y hy
      apply quotient.2 y
      rw [← eqR]
      exact (summands_derive_pack c xs hx y).mpr ⟨p,hp,hy⟩
    rw [eq, eqT] at haq
    exact (insert p pCovered).2 a haq
  · apply other.2 a
    rw [← eqT]
    exact (summands_derive_pack c ys hy a).mpr ⟨q,hp,haq⟩

def PrimitiveClosed (basis : Finset Reg) : Prop :=
  ∀ c r, r ∈ basis → r.Normal → Covered basis (derive c r)

def HasBasis (r : Reg) : Prop := ∃ basis, PrimitiveClosed basis ∧ Covered basis r

theorem then_has_basis {r t : Reg} (hr : HasBasis r) (ht : HasBasis t) :
    HasBasis (thenReg r t) := by
  obtain ⟨a, ac, ar⟩ := hr
  obtain ⟨b, bc, bt⟩ := ht
  let out := continuations a t ∪ b
  have keepPrefix : continuations a t ⊆ out := Finset.subset_union_left
  have keepTail : b ⊆ out := Finset.subset_union_right
  refine ⟨out, ?_, enlarge keepPrefix (cont_cover ar bt.1)⟩
  intro c q hq nq
  rcases Finset.mem_union.mp hq with chain | tail
  · obtain ⟨p,hp,part⟩ := Finset.mem_biUnion.mp chain
    have pCover := (carrier_iff a p).mp hp
    have whole := then_step a out c p t pCover.1 bt.1 ((closes_of_summands a ac) c p pCover)
      (enlarge keepTail ((closes_of_summands b bc) c t bt)) (fun y hy => enlarge keepPrefix (cont_cover hy bt.1))
    exact ⟨derive_normal _ q nq, fun z hz => whole.2 z
      (summand_derivative c (thenReg p t) q (then_normal pCover.1 bt.1)
        (List.mem_toFinset.mp part) z hz)⟩
  · exact enlarge keepTail (bc c q tail nq)

theorem star_has_basis {r : Reg} (h : HasBasis r) (item : r.StarItem) :
    HasBasis (.star r) := by
  obtain ⟨base, closed, start⟩ := h
  let t := Reg.star r
  let out := continuations base t ∪ {t}
  have nt : t.Normal := Reg.Normal.star start.1 item
  have keep : continuations base t ⊆ out := Finset.subset_union_left
  have starStep (c : Scalar) : Covered out (derive c t) := by
    have eq : derive c t = thenReg (derive c r) t := by
      simp only [t, derive, deriveWith, thenReg]
    rw [eq]
    exact enlarge keep (cont_cover (closes_of_summands base closed c r start) nt)
  refine ⟨out, ?_, ⟨nt, ?_⟩⟩
  · intro c q hq nq
    rcases Finset.mem_union.mp hq with chain | root
    · obtain ⟨p, hp, part⟩ := Finset.mem_biUnion.mp chain
      have pCover := (carrier_iff base p).mp hp
      have whole := then_step base out c p t pCover.1 nt
        (closes_of_summands base closed c p pCover) (starStep c)
        (fun y hy => enlarge keep (cont_cover hy nt))
      exact ⟨derive_normal _ q nq, fun z hz => whole.2 z
        (summand_derivative c (thenReg p t) q (then_normal pCover.1 nt)
          (List.mem_toFinset.mp part) z hz)⟩
    · have eq := Finset.mem_singleton.mp root
      exact eq.symm ▸ starStep c
  · intro q hq
    have eq : q = t := List.mem_singleton.mp hq
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr eq)

private theorem null_covered (basis : Finset Reg) : Covered basis .null :=
  ⟨Reg.Normal.null, fun q hq => by cases hq⟩

theorem eps_has_basis : HasBasis .eps := by
  refine ⟨{.eps}, ?_, ⟨Reg.Normal.eps, ?_⟩⟩
  · intro c r hr _
    rw [Finset.mem_singleton.mp hr, derive, deriveWith]
    exact null_covered _
  · exact fun q hq => Finset.mem_singleton.mpr (List.mem_singleton.mp hq)

theorem atom_has_basis (ranges : List Interval) (nonempty : ranges ≠ []) :
    HasBasis (.atom ranges) := by
  let basis : Finset Reg := {Reg.atom ranges, Reg.eps}
  refine ⟨basis, ?_, ⟨Reg.Normal.atom nonempty, ?_⟩⟩
  · intro c r hr _
    rcases Finset.mem_insert.mp hr with eq | eq
    · rw [eq, derive, deriveWith]
      cases Reg.label ranges c
      · exact null_covered _
      · exact enlarge (Finset.subset_insert _ _) (show Covered {Reg.eps} .eps from
          ⟨Reg.Normal.eps, fun q hq => Finset.mem_singleton.mpr (List.mem_singleton.mp hq)⟩)
    · rw [Finset.mem_singleton.mp eq, derive, deriveWith]
      exact null_covered _
  · intro q hq
    exact Finset.mem_insert.mpr (Or.inl (List.mem_singleton.mp hq))

theorem pack_has_basis (rs : List Reg) (h : Clean rs)
    (good : ∀ r ∈ rs, HasBasis r) : HasBasis (pack rs) := by
  induction rs with
  | nil => exact eps_has_basis
  | cons r rs ih =>
      have rest := ih (clean_cons h).2 (fun q hq => good q (List.mem_cons_of_mem _ hq))
      rw [← then_pack r rs h]
      exact then_has_basis (good r List.mem_cons_self) rest

private theorem union_basis (rs : List Reg) (h : ∀ r ∈ rs, HasBasis r) :
    ∃ basis, PrimitiveClosed basis ∧ ∀ r ∈ rs, Covered basis r := by
  induction rs with
  | nil =>
      exact ⟨∅, fun c r h n => False.elim (Finset.notMem_empty r h),
        fun r hr => by cases hr⟩
  | cons r rs ih =>
      obtain ⟨a, ac, ar⟩ := h r List.mem_cons_self
      obtain ⟨b, bc, br⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨a ∪ b, ?_, ?_⟩
      · intro c q hq hn
        rcases Finset.mem_union.mp hq with hq | hq
        · exact enlarge Finset.subset_union_left (ac c q hq hn)
        · exact enlarge Finset.subset_union_right (bc c q hq hn)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact enlarge Finset.subset_union_left ar
        · exact enlarge Finset.subset_union_right (br q hq)

theorem normal_has_basis (r : Reg) (h : r.Normal) : HasBasis r := by
  revert h
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, r.Normal → HasBasis r) with
  | null =>
      intro _
      exact ⟨∅, fun c r h n => False.elim (Finset.notMem_empty r h), null_covered _⟩
  | eps => intro _; exact eps_has_basis
  | atom ranges =>
      intro good
      cases good with | atom h => exact atom_has_basis ranges h
  | star body ih =>
      intro good
      cases good with | star hb item => exact star_has_basis (ih hb) item
  | concat rs ih =>
      intro good
      have cleaned : Clean rs := by
        cases good with | concat _ norm item => exact fun q hq => ⟨norm q hq,item q hq⟩
      have same : pack rs = .concat rs := pack_factors (.concat rs) good
      rw [← same]
      exact pack_has_basis rs cleaned (fun q hq => ih q hq (cleaned q hq).1)
  | alt rs ih =>
      intro good
      have hn : ∀ q ∈ rs, q.Normal := by
        cases good with | alt _ _ _ norm _ => exact norm
      obtain ⟨b, closed, covered⟩ := union_basis rs (fun q hq => ih q hq (hn q hq))
      refine ⟨b, closed, good, ?_⟩
      intro q hq
      have qCover := covered q hq
      have item : q.AltItem := by
        cases good with | alt _ _ _ _ item => exact item q hq
      apply qCover.2 q
      cases q <;> simp_all [Reg.AltItem, summands]
  | nil => rename_i q h n; cases h
  | cons r rs ih it =>
      rename_i q h n
      rcases List.mem_cons.mp h with rfl | ht
      · exact ih n
      · exact it q ht n

/-- Finite structural closure of the actual normalized derivative, with the
power-set bound from the constructed basis. The construction permits nested
alternations under concatenation and preserves those residual keys exactly. -/
theorem derivative_closed_finite_carrier (r : Reg) (h : r.Normal) :
    ∃ basis states : Finset Reg,
      states = carrier basis ∧ r ∈ states ∧ states.card ≤ 2 ^ basis.card ∧
      ∀ c q, q ∈ states → derive c q ∈ states := by
  obtain ⟨basis, closed, start⟩ := normal_has_basis r h
  refine ⟨basis, carrier basis, rfl, (carrier_iff basis r).mpr start, carrier_card basis, ?_⟩
  intro c q hq
  exact (carrier_iff basis (derive c q)).mpr
    (closes_of_summands basis closed c q ((carrier_iff basis q).mp hq))

end RegexRel.RustDerivativeCarrier
