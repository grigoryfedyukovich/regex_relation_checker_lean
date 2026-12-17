module

public import RegexRel.RustDerivativeSearch
public import RegexRel.AntimirovFinite

@[expose] public section

namespace RegexRel.RustLinearForm

open PublicAst RustResidualAlgebra RustResidualFrontier RustDerivativeCarrier

abbrev LinearForm := List Reg

/-- Remove structural nulls and exact duplicates, then sort. An Alt member
remains one structural term in a linear form. -/
def canonical (parts : List Reg) : LinearForm :=
  ((parts.filter (fun r => decide (r ≠ .null))).dedup).mergeSort Reg.ordered

theorem mem_canonical (p : Reg) (parts : List Reg) :
    p ∈ canonical parts ↔ p ∈ parts ∧ p ≠ .null := by
  simp [canonical, List.mem_mergeSort, List.mem_dedup]

def Canonical (form : LinearForm) : Prop :=
  form.Nodup ∧ form.Pairwise (fun a b => a.ordered b = true) ∧ .null ∉ form

theorem canonical_form (parts : List Reg) : Canonical (canonical parts) := by
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _),
    List.pairwise_mergeSort Reg.ordered_trans Reg.ordered_total _, ?_⟩
  exact fun h => (mem_canonical .null parts).mp h |>.2 rfl

theorem form_unique (a b : LinearForm) (ha : Canonical a) (hb : Canonical b)
    (same : a.toFinset = b.toFinset) : a = b := by
  apply RustResidualCache.sorted_unique a b ha.1 hb.1 ha.2.1 hb.2.1
  intro r
  rw [← List.mem_toFinset, ← List.mem_toFinset, same]

def plus (a b : LinearForm) : LinearForm := canonical (a ++ b)

def thenAll (a : LinearForm) (tail : Reg) : LinearForm :=
  canonical (a.map (thenReg · tail))

def denote (a : LinearForm) : Language Scalar := unionLanguages (a.map Reg.denote)

theorem mem_denote (w : List Scalar) (rs : LinearForm) :
    w ∈ denote rs ↔ ∃ r ∈ rs, w ∈ r.denote := by
  induction rs with
  | nil => simp only [denote, List.map_nil, unionLanguages, Language.notMem_zero,
      List.not_mem_nil, false_and, exists_false]
  | cons r rs ih =>
    simp only [denote, List.map_cons, unionLanguages, Language.mem_add, List.mem_cons]
    change (_ ∨ w ∈ denote rs) ↔ _
    rw [ih]
    constructor
    · rintro (one | ⟨x,hx,yes⟩)
      · exact ⟨r,Or.inl rfl,one⟩
      · exact ⟨x,Or.inr hx,yes⟩
    · rintro ⟨x, rfl | hx,yes⟩
      · exact Or.inl yes
      · exact Or.inr ⟨x,hx,yes⟩

theorem canonical_denote (parts : List Reg) : denote (canonical parts) = denote parts := by
  ext w
  simp only [mem_denote, mem_canonical]
  constructor
  · rintro ⟨r,⟨hr,_⟩,hw⟩
    exact ⟨r,hr,hw⟩
  · rintro ⟨r,hr,hw⟩
    have live : r ≠ .null := by
      rintro rfl
      rw [Reg.denote] at hw
      exact Language.notMem_zero w hw
    exact ⟨r,⟨hr,live⟩,hw⟩

theorem denote_append (a b : List Reg) : denote (a ++ b) = denote a + denote b := by
  induction a with
  | nil => simp [denote, unionLanguages]
  | cons a as ih =>
      change a.denote + denote (as ++ b) = (a.denote + denote as) + denote b
      rw [ih, add_assoc]

theorem plus_correct (a b : LinearForm) : denote (plus a b) = denote a + denote b := by
  rw [plus, canonical_denote, denote_append]

theorem thenReg_denote (r tail : Reg) : (thenReg r tail).denote = r.denote * tail.denote := by
  simp [thenReg, Reg.mkConcat_correct, concatLanguages]

theorem map_then_denote (a : LinearForm) (tail : Reg) :
    denote (a.map (thenReg · tail)) = denote a * tail.denote := by
  induction a with
  | nil => simp [denote, unionLanguages]
  | cons a as ih =>
    change (thenReg a tail).denote + denote (as.map (thenReg · tail)) =
      (a.denote + denote as) * tail.denote
    rw [thenReg_denote, ih, add_mul]

theorem thenAll_correct (a : LinearForm) (tail : Reg) :
    denote (thenAll a tail) = denote a * tail.denote := by
  rw [thenAll, canonical_denote, map_then_denote]

def concatPartial : List (Reg × List Reg) → List Reg
  | [] => []
  | (r,ds) :: rs =>
      ds.map (thenReg · (Reg.mkConcat (rs.map Prod.fst))) ++
        if nullable r then concatPartial rs else []

/-- Eager reading of each production branch. The singleton suffix uses the
child's exact value. In a list of one child, the trailing epsilon operation
preserves every normalized derivative term. -/
def rawPartial (c : Scalar) : Reg → List Reg
  | .null | .eps => []
  | .atom ranges => if Reg.label ranges c then [.eps] else []
  | .concat parts => concatPartial (parts.map (fun r => (r, rawPartial c r)))
  | .alt branches => branches.flatMap (rawPartial c)
  | .star body => (rawPartial c body).map (thenReg · (.star body))

def partialVector (c : Scalar) (r : Reg) : LinearForm := canonical (rawPartial c r)

def step (c : Scalar) (rs : LinearForm) : LinearForm := canonical (rs.flatMap (rawPartial c))

def wordStep : LinearForm → List Scalar → LinearForm
  | rs, [] => rs
  | rs, c :: cs => wordStep (step c rs) cs

private theorem concatPartial_correct (c : Scalar) (rs : List (Reg × List Reg))
    (h : ∀ e ∈ rs, denote e.2 = leftQuotient c e.1.denote) :
    denote (concatPartial rs) = leftQuotient c (concatLanguages (rs.map (Reg.denote ∘ Prod.fst))) := by
  induction rs with
  | nil => simp [concatPartial, denote, unionLanguages, concatLanguages]
  | cons e rs ih =>
    obtain ⟨r,ds⟩ := e
    have head : denote ds = leftQuotient c r.denote := h (r,ds) List.mem_cons_self
    have tail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [Function.comp_def] at tail
    classical
    by_cases b : nullable r = true
    · have yes := (nullable_correct r).mp b
      simp [concatPartial, b, List.map_map, Function.comp_def, concatLanguages,
        denote_append, map_then_denote, Reg.mkConcat_correct, leftQuotient_concat,
        yes, head, tail]
    · have no : [] ∉ r.denote := fun hw => b ((nullable_correct r).mpr hw)
      simp [concatPartial, b, List.map_map, Function.comp_def, concatLanguages,
        map_then_denote, Reg.mkConcat_correct, leftQuotient_concat, no, head]

private theorem flatMap_quotient (c : Scalar) (rs : List Reg)
    (h : ∀ r ∈ rs, denote (rawPartial c r) = leftQuotient c r.denote) :
    denote (rs.flatMap (rawPartial c)) = leftQuotient c (denote rs) := by
  induction rs with
  | nil => simp [denote, unionLanguages]
  | cons r rs ih =>
      simp only [List.flatMap_cons, denote_append, h r List.mem_cons_self,
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      change _ = leftQuotient c (r.denote + denote rs)
      rw [leftQuotient_add]

theorem rawPartial_correct (c : Scalar) (r : Reg) :
    denote (rawPartial c r) = leftQuotient c r.denote := by
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, denote (rawPartial c r) = leftQuotient c r.denote) with
  | null | eps => simp [rawPartial, denote, unionLanguages, Reg.denote]
  | atom ranges =>
      have spec := leftQuotient_atom Reg.label ranges c
      rw [show (Reg.atom ranges).denote = (Regex.atom ranges).denote Reg.label by
        simp only [Reg.denote, Regex.denote_atom]; rfl, spec]
      cases h : Reg.label ranges c <;> simp [rawPartial, h, denote, Reg.denote, unionLanguages]
  | concat rs ih =>
      rw [rawPartial,Reg.denote]
      have ok (e) (he : e ∈ rs.map (fun r => (r,rawPartial c r))) :
          denote e.2 = leftQuotient c e.1.denote := by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
        exact ih r hr
      simpa only [List.map_map, Function.comp_def] using concatPartial_correct c _ ok
  | alt rs ih => simpa only [rawPartial,Reg.denote,denote] using flatMap_quotient c rs ih
  | star r ih =>
      simp [rawPartial,map_then_denote,Reg.denote,leftQuotient_star,ih]
  | nil => rename_i q h; cases h
  | cons r rs ih it =>
      rename_i q h
      rcases List.mem_cons.mp h with rfl | hm
      · exact ih
      · exact it q hm

theorem partial_correct (c : Scalar) (r : Reg) :
    denote (partialVector c r) = leftQuotient c r.denote := by
  rw [partialVector, canonical_denote, rawPartial_correct]

theorem step_correct (c : Scalar) (a : LinearForm) :
    denote (step c a) = leftQuotient c (denote a) := by
  rw [step,canonical_denote,flatMap_quotient c a (fun r _ => rawPartial_correct c r)]

theorem wordStep_correct (rs : LinearForm) (prefixWord tail : List Scalar) :
    tail ∈ denote (wordStep rs prefixWord) ↔ prefixWord ++ tail ∈ denote rs := by
  induction prefixWord generalizing rs with
  | nil => rfl
  | cons c cs ih => rw [wordStep, ih, step_correct]; rfl

/-- Connects the eager production vector to the existing binary Antimirov
machine at the semantic interface used by both backends. -/
theorem binary_partial_bridge (c : Scalar) (r : Reg) :
    denote (partialVector c r) = RegexRel.linearDenote Reg.label
      (RegexRel.partialDerive Reg.label r.toBinary c) := by
  rw [partial_correct, RegexRel.partialDerive_correct, Reg.toBinary_correct]

private theorem concatPartial_normal (rows : List (Reg × List Reg))
    (ready : ∀ e ∈ rows, e.1.Normal ∧ ∀ p ∈ e.2, p.Normal) :
    ∀ p ∈ concatPartial rows, p.Normal := by
  induction rows with
  | nil => intro p hp; cases hp
  | cons row rows ih =>
      obtain ⟨r,ps⟩ := row
      have tail := ih (fun e he => ready e (List.mem_cons_of_mem _ he))
      have ht : (Reg.mkConcat (rows.map Prod.fst)).Normal := by
        apply Reg.mkConcat_normal
        intro r hr
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
        exact (ready e (List.mem_cons_of_mem _ he)).1
      intro p hp
      simp only [concatPartial,List.mem_append] at hp
      rcases hp with first | rest
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp first
        exact then_normal ((ready (r,ps) List.mem_cons_self).2 p hp) ht
      · by_cases b : nullable r = true
        · exact tail p (by simpa only [ite_eq_left b] using rest)
        · simp [b] at rest

theorem rawPartial_normal (c : Scalar) (r : Reg) (ready : r.Normal) :
    ∀ p ∈ rawPartial c r, p.Normal := by
  revert ready
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, r.Normal → ∀ p ∈ rawPartial c r, p.Normal) with
  | null | eps => intro _ p hp; simp [rawPartial] at hp
  | atom ranges =>
      intro _ p hp
      cases h : Reg.label ranges c
      · simp [rawPartial,h] at hp
      · simp [rawPartial,h] at hp
        exact hp.symm ▸ Reg.Normal.eps
  | concat rs ih =>
      intro hn p hp
      cases hn with
      | concat _ good _ =>
          simp only [rawPartial] at hp
          apply concatPartial_normal _ _ p hp
          intro e he
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
          exact ⟨good r hr,ih r hr (good r hr)⟩
  | alt rs ih =>
      intro hn p hp
      cases hn with
      | alt _ _ _ good _ =>
          simp only [rawPartial] at hp
          obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
          exact ih r hr (good r hr) p hp
  | star r ih =>
      intro hn p hp
      have nr : r.Normal := by cases hn with | star h _ => exact h
      simp only [rawPartial] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact then_normal (ih nr q hq) hn
  | nil => rename_i q h hn p hp; cases h
  | cons r rs ih it =>
      rename_i q h hn p hp
      rcases List.mem_cons.mp h with rfl | hq
      · exact ih hn p hp
      · exact it q hq hn p hp

def peels (c : Scalar) : List Reg → List Reg
  | [] => []
  | r :: rs => (rawPartial c r).map (thenReg · (pack rs)) ++
      if nullable r then peels c rs else []

private theorem concatPartial_peels (c : Scalar) (rs : List Reg) (clean : Clean rs) :
    concatPartial (rs.map (fun r => (r,rawPartial c r))) = peels c rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have tail := (clean_cons clean).2
      simp only [List.map_cons,concatPartial,List.map_map,Function.comp_def,List.map_id',
        mkConcat_clean rs tail,peels,ih tail]

theorem rawPartial_pack (c : Scalar) (rs : List Reg) (clean : Clean rs) :
    rawPartial c (pack rs) = peels c rs := by
  cases rs with
  | nil => simp only [pack,rawPartial,peels]
  | cons r rs =>
      cases rs with
      | nil =>
          have hn := (clean_cons clean).1.1
          have rightId : (rawPartial c r).map (thenReg · .eps) = rawPartial c r := by
            calc
              _ = (rawPartial c r).map (fun q => q) :=
                List.map_congr_left (fun q hq => then_eps_right q (rawPartial_normal c r hn q hq))
              _ = _ := List.map_id' _
          simp only [pack,peels,rightId]
          simp only [ite_self,List.append_nil]
      | cons q rs =>
          simp only [pack,rawPartial]
          exact concatPartial_peels c (r :: q :: rs) clean

theorem peels_append (c : Scalar) (xs ys : List Reg) (hx : Clean xs) (hy : Clean ys)
    (p : Reg) (hp : p ∈ peels c (xs ++ ys)) :
    (∃ r ∈ peels c xs, p = thenReg r (pack ys)) ∨ p ∈ peels c ys := by
  induction xs with
  | nil => exact Or.inr hp
  | cons r xs ih =>
      obtain ⟨⟨nr,_⟩,rest⟩ := clean_cons hx
      simp only [List.cons_append,peels,List.mem_append] at hp
      rcases hp with first | later
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp first
        refine Or.inl ⟨thenReg d (pack xs), ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
        · exact (then_pack_append d (rawPartial_normal c r nr d hd) xs ys rest hy).symm
      · by_cases b : nullable r = true
        · have recursed : p ∈ peels c (xs ++ ys) := by simpa only [ite_eq_left b] using later
          rcases ih rest recursed with ⟨m,hm,e⟩ | other
          · apply Or.inl
            exact ⟨m,List.mem_append_right _ (by simpa only [ite_eq_left b] using hm),e⟩
          · exact Or.inr other
        · simp [b] at later

/-- Structural decomposition of the Antimirov terms across normalized
concatenation. Alphabet coverage and language equivalence alone would not
give this inclusion of exact residual values. -/
theorem rawPartial_then (c : Scalar) (r t : Reg) (hr : r.Normal) (ht : t.Normal)
    (p : Reg) (hp : p ∈ rawPartial c (thenReg r t)) :
    (∃ q ∈ rawPartial c r, p = thenReg q t) ∨ p ∈ rawPartial c t := by
  by_cases zr : r = .null
  · subst r; simp [then_null_left,rawPartial] at hp
  by_cases zt : t = .null
  · subst t; simp [then_null_right,rawPartial] at hp
  have hx := factors_clean r hr zr
  have hy := factors_clean t ht zt
  rw [then_flat r t zr zt, rawPartial_pack c _ (clean_append hx hy)] at hp
  have shape := peels_append c _ _ hx hy p hp
  rw [← rawPartial_pack c _ hx, ← rawPartial_pack c _ hy, pack_factors r hr, pack_factors t ht] at shape
  exact shape

structure Basis (terms : Finset Reg) : Prop where
  well : ∀ r ∈ terms, r.Normal
  derivative : ∀ r ∈ terms, ∀ c p, p ∈ rawPartial c r → p ∈ terms

def HasSupport (r : Reg) : Prop := ∃ terms : Finset Reg, Basis terms ∧ r ∈ terms

theorem then_support {r t : Reg} (left : HasSupport r) (right : HasSupport t) :
    HasSupport (thenReg r t) := by
  obtain ⟨a,ha,inA⟩ := left
  obtain ⟨b,hb,inB⟩ := right
  let out := (a.image (thenReg · t)) ∪ b
  have nt := hb.well t inB
  refine ⟨out,⟨?_,?_⟩,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,inA,rfl⟩)⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with left | right
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp left
      exact then_normal (ha.well s hs) nt
    · exact hb.well r right
  · intro r hr c p hp
    rcases Finset.mem_union.mp hr with fromLeft | fromRight
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp fromLeft
      rcases rawPartial_then c s t (ha.well s hs) nt p hp with ⟨q,hq,rfl⟩ | right
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q,ha.derivative s hs c q hq,rfl⟩)
      · exact Finset.mem_union_right _ (hb.derivative t inB c p right)
    · exact Finset.mem_union_right _ (hb.derivative r fromRight c p hp)

theorem star_support {r : Reg} (left : HasSupport r) (item : r.StarItem) :
    HasSupport (.star r) := by
  obtain ⟨a,ha,here⟩ := left
  let tail := Reg.star r
  let image := a.image (thenReg · tail)
  let out := insert tail image
  have nt : tail.Normal := Reg.Normal.star (ha.well r here) item
  have fresh (c : Scalar) (p : Reg) (hp : p ∈ rawPartial c tail) : p ∈ out := by
    simp only [tail,rawPartial] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q,ha.derivative r here c q hq,rfl⟩)
  refine ⟨out,⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | other
    · exact nt
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp other
      exact then_normal (ha.well q hq) nt
  · intro s hs c p hp
    rcases Finset.mem_insert.mp hs with rfl | other
    · exact fresh c p hp
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp other
      rcases rawPartial_then c q tail (ha.well q hq) nt p hp with ⟨x,hx,rfl⟩ | right
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,ha.derivative q hq c x hx,rfl⟩)
      · exact fresh c p right

theorem eps_support : HasSupport .eps := by
  refine ⟨{.eps}, ⟨?_,?_⟩,Finset.mem_singleton_self _⟩
  · intro r hr
    exact (Finset.mem_singleton.mp hr).symm ▸ Reg.Normal.eps
  · intro r hr c p hp
    rw [Finset.mem_singleton.mp hr] at hp
    simp [rawPartial] at hp

theorem pack_support (rs : List Reg) (h : Clean rs) (hs : ∀ r ∈ rs, HasSupport r) :
    HasSupport (pack rs) := by
  induction rs with
  | nil => exact eps_support
  | cons r rs ih =>
      rw [← then_pack r rs h]
      exact then_support (hs r List.mem_cons_self)
        (ih (clean_cons h).2 (fun q hq => hs q (List.mem_cons_of_mem _ hq)))

private theorem union_support (rs : List Reg) (hs : ∀ r ∈ rs, HasSupport r) :
    ∃ terms, Basis terms ∧ ∀ r ∈ rs, r ∈ terms := by
  induction rs with
  | nil => exact ⟨∅,⟨fun r h => False.elim (Finset.notMem_empty r h),
      fun r h => False.elim (Finset.notMem_empty r h)⟩,fun r h => by cases h⟩
  | cons r rs ih =>
      obtain ⟨a,ha,here⟩ := hs r List.mem_cons_self
      obtain ⟨b,hb,rest⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      refine ⟨a ∪ b,⟨?_,?_⟩,?_⟩
      · intro q hq
        exact (Finset.mem_union.mp hq).elim (ha.well q) (hb.well q)
      · intro q hq c p hp
        rcases Finset.mem_union.mp hq with one | two
        · exact Finset.mem_union_left _ (ha.derivative q one c p hp)
        · exact Finset.mem_union_right _ (hb.derivative q two c p hp)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | later
        · exact Finset.mem_union_left _ here
        · exact Finset.mem_union_right _ (rest q later)

theorem raw_support (r : Reg) (h : r.Normal) : HasSupport r := by
  revert h
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs, r.Normal → HasSupport r) with
  | null =>
      intro _
      refine ⟨{.null},⟨?_,?_⟩,Finset.mem_singleton_self _⟩
      · intro r hr
        exact (Finset.mem_singleton.mp hr).symm ▸ Reg.Normal.null
      · intro r hr c p hp
        rw [Finset.mem_singleton.mp hr] at hp
        simp [rawPartial] at hp
  | eps => intro _; exact eps_support
  | atom ranges =>
      intro h
      refine ⟨{.atom ranges,.eps},⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | he
        · exact h
        · exact (Finset.mem_singleton.mp he).symm ▸ Reg.Normal.eps
      · intro t ht c p hp
        rcases Finset.mem_insert.mp ht with rfl | he
        · simp only [rawPartial] at hp
          by_cases yes : Reg.label ranges c = true
          · simp only [ite_eq_left yes,List.mem_singleton] at hp
            exact hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp [yes] at hp
        · rw [Finset.mem_singleton.mp he] at hp
          simp [rawPartial] at hp
  | star r ih =>
      intro h
      cases h with | star nr item => exact star_support (ih nr) item
  | concat rs ih =>
      intro h
      have clean : Clean rs := by
        cases h with | concat _ normal items => exact fun q hq => ⟨normal q hq,items q hq⟩
      have same : pack rs = .concat rs := pack_factors (.concat rs) h
      rw [← same]
      exact pack_support rs clean (fun q hq => ih q hq (clean q hq).1)
  | alt rs ih =>
      intro h
      have normal : ∀ r ∈ rs, r.Normal := by
        cases h with | alt _ _ _ normal _ => exact normal
      obtain ⟨ts,ht,all⟩ := union_support rs (fun r hr => ih r hr (normal r hr))
      refine ⟨insert (.alt rs) ts,⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
      · intro r hr
        exact (Finset.mem_insert.mp hr).elim (fun e => e.symm ▸ h) (ht.well r)
      · intro r hr c p hp
        rcases Finset.mem_insert.mp hr with rfl | later
        · simp only [rawPartial] at hp
          obtain ⟨q,hq,inside⟩ := List.mem_flatMap.mp hp
          exact Finset.mem_insert_of_mem (ht.derivative q (all q hq) c p inside)
        · exact Finset.mem_insert_of_mem (ht.derivative r later c p hp)
  | nil => rename_i q h n; cases h
  | cons r rs ih it =>
      rename_i q h n
      rcases List.mem_cons.mp h with rfl | rest
      · exact ih n
      · exact it q rest n

theorem step_subset_basis {terms : Finset Reg} (basis : Basis terms)
    (a : LinearForm) (ha : a.toFinset ⊆ terms) (c : Scalar) : (step c a).toFinset ⊆ terms := by
  intro p hp
  simp only [step] at hp
  have matched := (mem_canonical p _).mp (List.mem_toFinset.mp hp)
  obtain ⟨q,hq,yes⟩ := List.mem_flatMap.mp matched.1
  exact basis.derivative q (ha (List.mem_toFinset.mpr hq)) c p yes

noncomputable def forms (terms : Finset Reg) : Finset LinearForm :=
  terms.powerset.image (fun s => canonical s.toList)

theorem forms_card (terms : Finset Reg) : (forms terms).card ≤ 2 ^ terms.card :=
  Finset.card_image_le.trans (Finset.card_powerset _).le

theorem forms_spec (terms : Finset Reg) (form : LinearForm) :
    form ∈ forms terms ↔ Canonical form ∧ form.toFinset ⊆ terms := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    refine ⟨canonical_form _, fun r hr => (Finset.mem_powerset.mp hs) ?_⟩
    exact Finset.mem_toList.mp ((mem_canonical _ _).mp (List.mem_toFinset.mp hr)).1
  · rintro ⟨h,contained⟩
    refine Finset.mem_image.mpr ⟨form.toFinset,Finset.mem_powerset.mpr contained,?_⟩
    apply form_unique _ _ (canonical_form _) h
    ext r
    simp only [List.mem_toFinset,mem_canonical,Finset.mem_toList]
    exact ⟨fun e => e.1,fun e => ⟨e,fun eq => h.2.2 (eq ▸ e)⟩⟩

theorem production_support_finite (r : Reg) (h : r.Normal) :
    ∃ basis : Finset Reg, Basis basis ∧ r ∈ basis ∧
      canonical [r] ∈ forms basis ∧ (forms basis).card ≤ 2 ^ basis.card ∧
      ∀ form ∈ forms basis, ∀ c, step c form ∈ forms basis := by
  obtain ⟨ts,ht,inTs⟩ := raw_support r h
  refine ⟨ts,ht,inTs,(forms_spec ts _).mpr ⟨canonical_form _,?_⟩,forms_card ts,?_⟩
  · intro t ht
    exact (List.mem_singleton.mp ((mem_canonical _ _).mp (List.mem_toFinset.mp ht)).1).symm ▸ inTs
  · intro form hf c
    exact (forms_spec ts _).mpr ⟨canonical_form _,
      step_subset_basis ht form ((forms_spec ts _).mp hf).2 c⟩

end RegexRel.RustLinearForm
