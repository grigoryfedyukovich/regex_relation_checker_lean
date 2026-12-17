module

public import RegexRel.RustResidualCache

@[expose] public section

namespace RegexRel.RustResidualFrontier

open PublicAst RustResidualAlgebra

mutual
  def nullable : Reg → Bool
    | .null | .atom _ => false
    | .eps | .star _ => true
    | .concat parts => nullableAll parts
    | .alt branches => nullableAny branches
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf

  def nullableAll : List Reg → Bool
    | [] => true
    | r :: rs => nullable r && nullableAll rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf <;> omega

  def nullableAny : List Reg → Bool
    | [] => false
    | r :: rs => nullable r || nullableAny rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf <;> omega
end

private theorem empty_mem_mul (a b : Language Scalar) :
    [] ∈ a * b ↔ [] ∈ a ∧ [] ∈ b := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨u, ha, v, hb, e⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    exact ⟨ha, hb⟩
  · exact fun ⟨ha, hb⟩ => ⟨[], ha, [], hb, rfl⟩

theorem nullable_correct (r : Reg) : nullable r = true ↔ [] ∈ r.denote := by
  induction r using Reg.rec
      (motive_2 := fun rs =>
        (nullableAll rs = true ↔ [] ∈ concatLanguages (rs.map Reg.denote)) ∧
        (nullableAny rs = true ↔ [] ∈ unionLanguages (rs.map Reg.denote))) with
  | null => simp only [nullable, Reg.denote, Bool.false_eq_true, Language.notMem_zero]
  | eps => simp only [nullable, Reg.denote, Language.mem_one]
  | atom ranges =>
      simp only [nullable, Reg.denote, Bool.false_eq_true]
      change False ↔ ∃ c, Reg.label ranges c = true ∧ [] = [c]
      simp
  | star r _ => simp only [nullable, Reg.denote, Language.nil_mem_kstar]
  | concat rs ih => exact (by simpa only [nullable, Reg.denote] using ih.1)
  | alt rs ih => exact (by simpa only [nullable, Reg.denote] using ih.2)
  | nil =>
      simp only [nullableAll, nullableAny, List.map_nil, concatLanguages, unionLanguages,
        Language.mem_one, Language.notMem_zero, Bool.false_eq_true, iff_self, and_self]
  | cons r rs ih it =>
      simp only [nullableAll, nullableAny, Bool.and_eq_true, Bool.or_eq_true, List.map_cons,
        concatLanguages, unionLanguages, empty_mem_mul, Language.mem_add, ih, it.1, it.2,
        iff_self, and_self]

/-- The two fields retain the peeled child and its recursive derivative.
The singleton suffix uses the child's result directly, as in the Rust
normalizing suffix call. -/
def concatDerivative : List (Reg × Reg) → Reg
  | [] => .null
  | (head, d) :: rest =>
      let tail := Reg.mkConcat (rest.map Prod.fst)
      let first := Reg.mkConcat [d, tail]
      if nullable head then
        let other := match rest with
          | [] => .null
          | [(_, d)] => d
          | r :: s :: rs => concatDerivative (r :: s :: rs)
        Reg.mkAlt [first, other]
      else first

/-- The uncached normalized recurrence, parameterized by the character-set
membership answers read by the caller. -/
def deriveWith (hits : List Interval → Bool) : Reg → Reg
  | .null | .eps => .null
  | .atom ranges => if hits ranges then .eps else .null
  | .concat parts => concatDerivative (parts.map (fun r => (r, deriveWith hits r)))
  | .alt branches => Reg.mkAlt (branches.map (deriveWith hits))
  | .star body => Reg.mkConcat [deriveWith hits body, .star body]

def derive (c : Scalar) (r : Reg) : Reg :=
  deriveWith (fun ranges => Reg.label ranges c) r

private theorem concatDerivative_correct (c : Scalar) (rs : List (Reg × Reg))
    (h : ∀ e ∈ rs, e.2.denote = leftQuotient c e.1.denote) :
    (concatDerivative rs).denote = leftQuotient c (concatLanguages (rs.map (Reg.denote ∘ Prod.fst))) := by
  induction rs with
  | nil => simp [concatDerivative, Reg.denote, concatLanguages]
  | cons entry rest ih =>
      obtain ⟨r, d⟩ := entry
      have head : d.denote = leftQuotient c r.denote := h (r,d) List.mem_cons_self
      have tail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      have tailBranch :
          (match rest with
          | [] => Reg.null
          | [(_, d)] => d
          | a :: b :: rs => concatDerivative (a :: b :: rs)).denote =
          leftQuotient c (concatLanguages (rest.map (Reg.denote ∘ Prod.fst))) := by
        cases rest with
        | nil => simp [Reg.denote, concatLanguages]
        | cons entry rest =>
            cases rest with
            | nil =>
                cases entry with
                | mk q dq =>
                    have hd := h (q,dq) (by simp)
                    simpa [concatLanguages, Function.comp_def] using hd
            | cons => exact tail
      simp only [Function.comp_def] at tailBranch
      rw [concatDerivative.eq_def]
      classical
      by_cases e : nullable r = true
      · have empty := (nullable_correct r).mp e
        simp [e, concatLanguages, unionLanguages, Reg.mkAlt_correct,
          Reg.mkConcat_correct, List.map_map, Function.comp_def, leftQuotient_concat,
          empty, head, tailBranch]
      · have empty : [] ∉ r.denote := e ∘ (nullable_correct r).mpr
        simp [e, concatLanguages, Reg.mkConcat_correct, List.map_map,
          Function.comp_def, leftQuotient_concat, empty, head]

private theorem altDerivative_correct (c : Scalar) (rs : List Reg)
    (h : ∀ r ∈ rs, (derive c r).denote = leftQuotient c r.denote) :
    unionLanguages (rs.map (fun r => (derive c r).denote)) =
      leftQuotient c (unionLanguages (rs.map Reg.denote)) := by
  induction rs with
  | nil => simp [unionLanguages]
  | cons r rs ih =>
      simp only [List.map_cons, unionLanguages, leftQuotient_add,
        h r List.mem_cons_self, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem derive_correct (c : Scalar) (r : Reg) :
    (derive c r).denote = leftQuotient c r.denote := by
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, (derive c r).denote = leftQuotient c r.denote) with
  | null | eps => simp [derive, deriveWith, Reg.denote]
  | atom ranges =>
      rw [derive, deriveWith]
      have spec := leftQuotient_atom Reg.label ranges c
      rw [show (Reg.atom ranges).denote = (Regex.atom ranges).denote Reg.label by
        simp only [Reg.denote, Regex.denote_atom]; rfl, spec]
      cases Reg.label ranges c <;> simp [Reg.denote]
  | concat rs ih =>
      rw [derive, deriveWith, Reg.denote]
      have h (e) (he : e ∈ rs.map (fun r => (r, derive c r))) :
          e.2.denote = leftQuotient c e.1.denote := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact ih r hr
      simpa only [List.map_map, Function.comp_def, derive] using
        concatDerivative_correct c _ h
  | alt rs ih =>
      simp only [derive, deriveWith, Reg.denote, Reg.mkAlt_correct, List.map_map, Function.comp_def]
      exact altDerivative_correct c rs ih
  | star r ih =>
      simp only [derive, deriveWith, Reg.denote, Reg.mkConcat_correct, List.map_cons, List.map_nil,
        concatLanguages, mul_one, leftQuotient_star]
      exact congrArg (fun l => l * KStar.kstar r.denote) ih
  | nil => rename_i r hr; cases hr
  | cons r rs ih it =>
      rename_i q h
      exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ ih) (it q)


theorem flatten_concat_items (rs : List Reg) (h : ∀ r ∈ rs, r.ConcatItem) :
    Reg.flattenConcat rs = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have head := h r List.mem_cons_self
      have tail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      cases r <;> simp [Reg.ConcatItem] at head
      all_goals simp [Reg.flattenConcat, tail]

theorem concat_exact_recurrence (c : Scalar) (head : Reg) (rs : List Reg)
    (h : ∀ r ∈ rs, r.ConcatItem) :
    let tail := Reg.mkConcat rs
    let first := Reg.mkConcat [derive c head, tail]
    derive c (.concat (head :: rs)) =
      if nullable head then Reg.mkAlt [first, derive c tail] else first := by
  simp only [derive, deriveWith, List.map_cons]
  rw [concatDerivative.eq_def]
  simp only [List.map_map, Function.comp_def]
  rw [show (rs.map fun x => x) = rs by exact List.map_id' rs]
  by_cases e : nullable head = true
  · simp only [ite_eq_left e]
    congr 2
    cases rs with
    | nil => simp only [List.map_nil, Reg.mkConcat, Reg.flattenConcat, deriveWith]
    | cons r rs =>
      have tail := flatten_concat_items (r :: rs) h
      cases rs with
      | nil => simp only [Reg.mkConcat, tail, List.map_cons, List.map_nil]
      | cons s rs => simp only [Reg.mkConcat, tail, List.map_cons, deriveWith]
  · simp only [ite_eq_right e]

private theorem concatDerivative_normal (rs : List (Reg × Reg))
    (h : ∀ e ∈ rs, e.1.Normal ∧ e.2.Normal) :
    (concatDerivative rs).Normal := by
  induction rs with
  | nil => exact Reg.Normal.null
  | cons e rs ih =>
      obtain ⟨r, d⟩ := e
      have next := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      let tail := Reg.mkConcat (rs.map Prod.fst)
      have tailGood : tail.Normal := by
        apply Reg.mkConcat_normal
        intro q hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        exact (h e (List.mem_cons_of_mem _ he)).1
      have firstGood : (Reg.mkConcat [d,tail]).Normal := by
        apply Reg.mkConcat_normal
        intro q hq
        rcases List.mem_cons.mp hq with hd | hq
        · exact hd.symm ▸ (h (r,d) List.mem_cons_self).2
        · exact (List.mem_singleton.mp hq).symm ▸ tailGood
      have otherGood : (match rs with
          | [] => Reg.null
          | [(_, d)] => d
          | a :: b :: rest => concatDerivative (a :: b :: rest)).Normal := by
        cases rs with
        | nil => exact Reg.Normal.null
        | cons e rs =>
            cases rs with
            | nil =>
                obtain ⟨q, dq⟩ := e
                exact (h (q,dq) (by simp)).2
            | cons => exact next
      rw [concatDerivative.eq_def]
      by_cases b : nullable r = true
      · simp only [ite_eq_left b]
        apply Reg.mkAlt_normal
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact firstGood
        · exact (List.mem_singleton.mp hq).symm ▸ otherGood
      · simp only [ite_eq_right b]
        exact firstGood

theorem derive_normal (tests : List Interval → Bool) (r : Reg) (good : r.Normal) :
    (deriveWith tests r).Normal := by
  revert good
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, r.Normal → (deriveWith tests r).Normal) with
  | null | eps =>
      intro _
      simp only [deriveWith]
      exact Reg.Normal.null
  | atom a =>
      intro _
      simp only [deriveWith]
      cases tests a
      · exact Reg.Normal.null
      · exact Reg.Normal.eps
  | star r ih =>
      intro good
      simp only [deriveWith]
      apply Reg.mkConcat_normal
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · cases good with | star hn _ => exact ih hn
      · exact (List.mem_singleton.mp hq).symm ▸ good
  | concat rs ih =>
      intro good
      cases good with
      | concat _ hg _ =>
          rw [deriveWith]
          apply concatDerivative_normal
          intro e he
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
          exact ⟨hg r hr, ih r hr (hg r hr)⟩
  | alt rs ih =>
      intro good
      cases good with
      | alt _ _ _ hg _ =>
          rw [deriveWith]
          apply Reg.mkAlt_normal
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          exact ih r hr (hg r hr)
  | nil => rename_i q h _; cases h
  | cons r rs ih it =>
      rename_i q h good
      rcases List.mem_cons.mp h with rfl | ht
      · exact ih good
      · exact it q ht good

def deriveWord : Reg → List Scalar → Reg
  | r, [] => r
  | r, c :: cs => deriveWord (derive c r) cs

theorem deriveWord_correct (r : Reg) (prefixWord suffix : List Scalar) :
    suffix ∈ (deriveWord r prefixWord).denote ↔ prefixWord ++ suffix ∈ r.denote := by
  induction prefixWord generalizing r with
  | nil => rfl
  | cons c cs ih =>
      rw [deriveWord, ih, derive_correct]
      rfl

def concatSets : List (Reg × List (List Interval)) → List (List Interval)
  | [] => []
  | (head, labels) :: rest => labels ++ if nullable head then concatSets rest else []

def firstSets : Reg → List (List Interval)
  | .null | .eps => []
  | .atom ranges => [ranges]
  | .concat parts => concatSets (parts.map (fun r => (r, firstSets r)))
  | .alt branches => branches.flatMap firstSets
  | .star body => firstSets body

private theorem concatSets_exhaustive (c : Scalar) (rows : List (Reg × List (List Interval)))
    (headSound : ∀ row ∈ rows, (∀ a ∈ row.2, Reg.label a c = false) →
      leftQuotient c row.1.denote = 0)
    (miss : ∀ a ∈ concatSets rows, Reg.label a c = false) :
    leftQuotient c (concatLanguages (rows.map (Reg.denote ∘ Prod.fst))) = 0 := by
  induction rows with
  | nil => simp [concatLanguages]
  | cons row rows ih =>
      obtain ⟨r, labels⟩ := row
      have hhead := headSound (r, labels) List.mem_cons_self
        (fun a ha => miss a (List.mem_append_left _ ha))
      have rest := ih (fun row hr => headSound row (List.mem_cons_of_mem _ hr))
      classical
      by_cases hn : nullable r = true
      · have tailMiss : ∀ a ∈ concatSets rows, Reg.label a c = false := by
          intro a ha
          apply miss a
          simp only [concatSets, ite_eq_left hn]
          exact List.mem_append_right _ ha
        have htail := rest tailMiss
        simp only [Function.comp_def] at htail
        simp [concatLanguages, Function.comp_def, leftQuotient_concat,
          (nullable_correct r).mp hn, hhead, htail]
      · have no : [] ∉ r.denote := hn ∘ (nullable_correct r).mpr
        simp [concatLanguages, Function.comp_def, leftQuotient_concat, no, hhead]

private theorem empty_alt_quotient (c : Scalar) (rs : List Reg)
    (h : ∀ r ∈ rs, leftQuotient c r.denote = 0) :
    leftQuotient c (unionLanguages (rs.map Reg.denote)) = 0 := by
  induction rs with
  | nil => simp [unionLanguages]
  | cons r rs ih =>
      simp only [List.map_cons, unionLanguages, leftQuotient_add, h r List.mem_cons_self,
        ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), zero_add]

theorem firstSets_exhaustive (c : Scalar) (r : Reg)
    (miss : ∀ ranges ∈ firstSets r, Reg.label ranges c = false) :
    leftQuotient c r.denote = 0 := by
  revert miss
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, (∀ a ∈ firstSets r, Reg.label a c = false) →
        leftQuotient c r.denote = 0) with
  | null | eps => intro _; simp [Reg.denote]
  | atom ranges =>
      intro miss
      have h := miss ranges (by simp [firstSets])
      rw [← derive_correct]
      simp [derive, deriveWith, h, Reg.denote]
  | concat rs ih =>
      intro miss
      rw [Reg.denote]
      have step (e) (he : e ∈ rs.map (fun r => (r, firstSets r))) :
          (∀ a ∈ e.2, Reg.label a c = false) → leftQuotient c e.1.denote = 0 := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact ih r hr
      simp only [firstSets] at miss
      simpa only [List.map_map, Function.comp_def] using
        concatSets_exhaustive c _ step miss
  | alt rs ih =>
      intro miss
      rw [Reg.denote]
      apply empty_alt_quotient c rs
      intro r hr
      apply ih r hr
      intro a ha
      exact miss _ (by simpa only [firstSets, List.mem_flatMap] using ⟨r, hr, ha⟩)
  | star r ih =>
      intro miss
      simp only [firstSets] at miss
      simp [Reg.denote, leftQuotient_star, ih miss]
  | nil => rename_i r hr miss; cases hr
  | cons r rs ih it =>
      rename_i q h miss
      rcases List.mem_cons.mp h with rfl | ht
      · exact ih miss
      · exact it q ht miss


private def ConcatAgreement (f g : Reg → Reg) : List Reg → Prop
  | [] => True
  | r :: rs => f r = g r ∧ (nullable r = true → ConcatAgreement f g rs)

private theorem concat_active_agreement (tests other : List Interval → Bool)
    (rs : List Reg) (h : ∀ r ∈ rs, (∀ a ∈ firstSets r, tests a = other a) →
      deriveWith tests r = deriveWith other r)
    (same : ∀ a ∈ concatSets (rs.map (fun r => (r, firstSets r))), tests a = other a) :
    ConcatAgreement (deriveWith tests) (deriveWith other) rs := by
  induction rs with
  | nil => exact trivial
  | cons r rs ih =>
      simp only [List.map_cons, concatSets] at same
      constructor
      · exact h r List.mem_cons_self (fun a ha => same a (List.mem_append_left _ ha))
      · intro empty
        apply ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
        intro a ha
        exact same a (List.mem_append_right _ (by simpa only [ite_eq_left empty] using ha))

private theorem concatDerivative_active (f g : Reg → Reg) (rs : List Reg)
    (agree : ConcatAgreement f g rs) :
    concatDerivative (rs.map (fun r => (r, f r))) =
      concatDerivative (rs.map (fun r => (r, g r))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have hr := agree.1
      have htail (hn : nullable r = true) := agree.2 hn
      simp only [List.map_cons]
      conv_lhs => rw [concatDerivative.eq_def]
      conv_rhs => rw [concatDerivative.eq_def]
      simp only [List.map_map, Function.comp_def, hr]
      by_cases hn : nullable r = true
      · simp only [ite_eq_left hn]
        congr 2
        cases rs with
        | nil => rfl
        | cons s rest =>
            cases rest with
            | nil => exact congrArg (fun x => [x]) (htail hn).1
            | cons t rest => exact congrArg (fun x => [x]) (ih (htail hn))
      · simp only [ite_eq_right hn]

theorem deriveWith_uniform (test other : List Interval → Bool) (r : Reg)
    (agrees : ∀ a ∈ firstSets r, test a = other a) :
    deriveWith test r = deriveWith other r := by
  revert agrees
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, (∀ a ∈ firstSets r, test a = other a) →
        deriveWith test r = deriveWith other r) with
  | null | eps => intro _; simp only [deriveWith]
  | atom ranges =>
      intro h
      have same := h ranges (by simp only [firstSets, List.mem_singleton])
      simp only [deriveWith, same]
  | concat rs ih =>
      intro h
      simp only [deriveWith]
      apply concatDerivative_active
      apply concat_active_agreement test other rs ih
      simpa only [firstSets] using h
  | alt rs ih =>
      intro h
      simp only [deriveWith]
      congr 1
      apply List.map_congr_left
      intro q hq
      apply ih q hq
      intro a ha
      exact h a (by simpa only [firstSets, List.mem_flatMap] using ⟨q, hq, ha⟩)
  | star r ih =>
      intro h
      simp only [firstSets] at h
      simp only [deriveWith, ih h]
  | nil => rename_i r hr h; cases hr
  | cons r rs ih it =>
      rename_i q h same
      rcases List.mem_cons.mp h with rfl | ht
      · exact ih same
      · exact it q ht same

theorem representative_transition (a b : Scalar) (r : Reg)
    (same : ∀ ranges ∈ firstSets r, Reg.label ranges a = Reg.label ranges b) :
    derive a r = derive b r := deriveWith_uniform _ _ r same

open RustSearchMachine (ProductQuery)

def deadEnd : ProductQuery → Bool → Bool → Bool
  | .overlap, l, r => l || r
  | .inclusion, l, _ => l
  | .equivalence, l, r => l && r

theorem prune_safe (q : ProductQuery) (l r : Language Scalar) (ld rd : Bool)
    (hl : ld = true → l = 0) (hr : rd = true → r = 0)
    (checked : deadEnd q ld rd = true) :
    RustNfaBackend.relationLanguage q l r = ∅ := by
  cases q with
  | overlap =>
      simp only [deadEnd, Bool.or_eq_true] at checked
      rcases checked with h | h
      · rw [hl h]
        ext w
        change (w ∈ (0 : Language Scalar) ∧ w ∈ r) ↔ False
        exact ⟨fun h => Language.notMem_zero w h.1, False.elim⟩
      · rw [hr h]
        ext w
        change (w ∈ l ∧ w ∈ (0 : Language Scalar)) ↔ False
        exact ⟨fun h => Language.notMem_zero w h.2, False.elim⟩
  | inclusion =>
      rw [hl checked]
      ext w
      change (w ∈ (0 : Language Scalar) ∧ w ∉ r) ↔ False
      exact ⟨fun h => Language.notMem_zero w h.1, False.elim⟩
  | equivalence =>
      simp only [deadEnd, Bool.and_eq_true] at checked
      obtain ⟨a,b⟩ := checked
      simp [RustNfaBackend.relationLanguage, hl a, hr b, Language.zero_def]

theorem omitted_class_dead (q : ProductQuery) (l r : Reg) (c : Scalar)
    (leftMiss : ∀ a ∈ firstSets l, Reg.label a c = false)
    (rightMiss : ∀ a ∈ firstSets r, Reg.label a c = false) :
    RustNfaBackend.relationLanguage q (derive c l).denote (derive c r).denote = ∅ := by
  rw [derive_correct, derive_correct]
  exact prune_safe q _ _ true true (fun _ => firstSets_exhaustive c l leftMiss)
    (fun _ => firstSets_exhaustive c r rightMiss) (by cases q <;> rfl)

/-- The same membership and transition semantics feed each binary query.
An all-false class can be omitted, while a dead right side alone cannot
prune an inclusion search. -/
theorem nullable_first_prune_correct (q : ProductQuery) (l r : Reg) (c : Scalar) :
    (nullable l = true ↔ [] ∈ l.denote) ∧
    (derive c l).denote = leftQuotient c l.denote ∧
    ((∀ a ∈ firstSets l, Reg.label a c = false) →
      (∀ a ∈ firstSets r, Reg.label a c = false) →
      RustNfaBackend.relationLanguage q (derive c l).denote (derive c r).denote = ∅) :=
  ⟨nullable_correct l, derive_correct c l, omitted_class_dead q l r c⟩

example : deadEnd .inclusion false true = false := rfl

end RegexRel.RustResidualFrontier
