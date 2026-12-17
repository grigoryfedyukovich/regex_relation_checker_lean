module

public import RegexRel.RustPartialDag

@[expose] public section

namespace RegexRel.RustAntimirovSearch

open RustResidualAlgebra RustResidualFrontier RustDerivativeCarrier
open RustPartialDag
open RustDerivativeSearch (Query Relation Limits)
open RustSearchMachine (ProductQuery)
open RustSearchOrder (Shortlex)

abbrev NormalReg := {r : Reg // r.Normal}
abbrev NormalForm := {rs : List Reg // ∀ r ∈ rs, r.Normal}

inductive Plan where
  | empty
  | leaf (reg : NormalReg)
  | union (one two : Plan)
  | many (plans : List Plan)
  | thenAll (plan : Plan) (tail : NormalReg)

def Plan.terms : Plan → Finset Reg
  | .empty => ∅
  | .leaf r => if r.val = .null then ∅ else {r.val}
  | .union a b => a.terms ∪ b.terms
  | .many plans => unionResults (plans.map Plan.terms)
  | .thenAll p t => attachTail p.terms t.val

structure Cursor where
  graph : Dag
  next : Nat

def emptyCursor : Cursor := ⟨fun _ => .empty,0⟩

def allocate (s : Cursor) (op : Op s.next) : Cursor where
  graph i := if h : s.next = i then h ▸ op else s.graph i
  next := s.next + 1

theorem allocate_root (s : Cursor) (op : Op s.next) :
    (allocate s op).graph s.next = op := by simp [allocate]

theorem allocate_old (s : Cursor) (op : Op s.next) (i : Nat) (hi : i < s.next) :
    (allocate s op).graph i = s.graph i := by
  have ne : s.next ≠ i := Nat.ne_of_gt hi
  simp [allocate,ne]

theorem eager_same_below (a b : Dag) (i : Nat) (same : ∀ j ≤ i, a j = b j) :
    eager a i = eager b i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      conv_lhs => rw [eager]
      conv_rhs => rw [eager]
      rw [same i (Nat.le_refl i)]
      cases b i with
      | empty | leaf => rfl
      | union l r =>
          exact congrArg₂ (· ∪ ·)
            (ih l.val l.isLt (fun j hj => same j (Nat.le_trans hj (Nat.le_of_lt l.isLt))))
            (ih r.val r.isLt (fun j hj => same j (Nat.le_trans hj (Nat.le_of_lt r.isLt))))
      | many ids =>
          apply congrArg unionResults
          apply List.map_congr_left
          intro j hj
          exact ih j.val j.isLt (fun k hk => same k (Nat.le_trans hk (Nat.le_of_lt j.isLt)))
      | thenAll j tail _ =>
          exact congrArg (attachTail · tail)
            (ih j.val j.isLt (fun k hk => same k (Nat.le_trans hk (Nat.le_of_lt j.isLt))))

def Stable (a b : Cursor) : Prop :=
  ∀ i < a.next, b.graph i = a.graph i

theorem stable_refl (a : Cursor) : Stable a a := fun _ _ => rfl

theorem stable_trans {a b c : Cursor} (ab : Stable a b) (bc : Stable b c)
    (bound : a.next ≤ b.next) : Stable a c :=
  fun i hi => (bc i (Nat.lt_of_lt_of_le hi bound)).trans (ab i hi)

theorem stable_terms {a b : Cursor} (same : Stable a b) (i : Fin a.next) :
    eager b.graph i.val = eager a.graph i.val :=
  eager_same_below _ _ _ (fun j hj => same j (Nat.lt_of_le_of_lt hj i.isLt))

structure Build (before : Cursor) where
  after : Cursor
  root : Fin after.next
  grew : before.next ≤ after.next
  frozen : Stable before after

structure BuildGroup (before : Cursor) where
  after : Cursor
  roots : List (Fin after.next)
  grew : before.next ≤ after.next
  frozen : Stable before after

def finish (s : Cursor) (op : Op s.next) : Build s :=
  ⟨allocate s op,⟨s.next,Nat.lt_succ_self _⟩,Nat.le_succ _,allocate_old s op⟩

def Build.transfer {before middle : Cursor}
    (first : Stable before middle) (grew : before.next ≤ middle.next)
    (rest : Build middle) : Build before :=
  ⟨rest.after,rest.root,grew.trans rest.grew,stable_trans first rest.frozen grew⟩

theorem term_after_allocate (s : Cursor) (op : Op s.next) (r : Fin s.next) :
    eager (allocate s op).graph r = eager s.graph r := stable_terms (allocate_old s op) r

mutual
  /-- A topological allocator whose older IDs remain valid across each
  append, including references retained in a term cache. -/
  def compile (p : Plan) (state : Cursor) : Build state :=
    match p with
    | .empty => finish state .empty
    | .leaf r => finish state (.leaf r.val r.property)
    | .union a b =>
        let x := compile a state
        let y := compile b x.after
        let left := Fin.castLE y.grew x.root
        let tail := finish y.after (.union left y.root)
        tail.transfer (stable_trans x.frozen y.frozen x.grew) (x.grew.trans y.grew)
    | .many plans =>
        let group := compileMany plans state
        let tail := finish group.after (.many group.roots)
        tail.transfer group.frozen group.grew
    | .thenAll p t =>
        let root := compile p state
        let tail := finish root.after (.thenAll root.root t.val t.property)
        tail.transfer root.frozen root.grew
  termination_by sizeOf p
  decreasing_by all_goals simp_wf <;> omega

  def compileMany (ps : List Plan) (state : Cursor) : BuildGroup state :=
    match ps with
    | [] => ⟨state,[],Nat.le_refl _,stable_refl _⟩
    | p :: ps =>
        let head := compile p state
        let tail := compileMany ps head.after
        let first := Fin.castLE tail.grew head.root
        ⟨tail.after,first :: tail.roots,head.grew.trans tail.grew,
          stable_trans head.frozen tail.frozen head.grew⟩
  termination_by sizeOf ps
  decreasing_by all_goals simp_wf <;> omega
end

def builtTerms {s : Cursor} (b : Build s) : Finset Reg :=
  eager b.after.graph b.root.val

def builtGroupTerms {s : Cursor} (b : BuildGroup s) : List (Finset Reg) :=
  b.roots.map (fun r => eager b.after.graph r.val)

theorem compile_terms (p : Plan) (s : Cursor) : builtTerms (compile p s) = p.terms := by
  revert s
  induction p using Plan.rec
      (motive_2 := fun ps => ∀ s, builtGroupTerms (compileMany ps s) = ps.map Plan.terms) with
  | empty =>
      intro s
      rw [compile,Plan.terms,builtTerms,finish,eager,allocate_root]
  | leaf r =>
      intro s
      rw [compile,Plan.terms,builtTerms,finish,eager,allocate_root]
  | union a b ia ib =>
      intro s
      rw [compile,Plan.terms]
      simp only [builtTerms,Build.transfer,finish]
      let x := compile a s
      let y := compile b x.after
      let op := Op.union (Fin.castLE y.grew x.root) y.root
      change eager (allocate y.after op).graph y.after.next = _
      rw [eager,allocate_root]
      change eager (allocate y.after op).graph (Fin.castLE y.grew x.root) ∪
        eager (allocate y.after op).graph y.root = _
      rw [term_after_allocate,term_after_allocate]
      exact congrArg₂ (· ∪ ·) ((stable_terms y.frozen x.root).trans (ia s)) (ib x.after)
  | many ps ih =>
      intro s
      rw [compile,Plan.terms]
      simp only [builtTerms,Build.transfer,finish]
      let b := compileMany ps s
      let op := Op.many b.roots
      change eager (allocate b.after op).graph b.after.next = _
      rw [eager,allocate_root]
      change unionResults (b.roots.map (fun r : Fin b.after.next =>
        eager (allocate b.after op).graph r.val)) = _
      apply congrArg unionResults
      exact (List.map_congr_left (fun r _ => term_after_allocate b.after op r)).trans (ih s)
  | thenAll p t ih =>
      intro s
      rw [compile,Plan.terms]
      simp only [builtTerms,Build.transfer,finish]
      let b := compile p s
      let op := Op.thenAll b.root t.val t.property
      change eager (allocate b.after op).graph b.after.next = _
      rw [eager,allocate_root]
      change attachTail (eager (allocate b.after op).graph b.root) t.val = _
      exact congrArg (attachTail · t.val) (term_after_allocate b.after op b.root |>.trans (ih s))
  | nil =>
      rename_i s
      rw [compileMany,builtGroupTerms]
      rfl
  | cons p ps head tail =>
      rename_i s
      rw [compileMany,builtGroupTerms]
      let a := compile p s
      let b := compileMany ps a.after
      change eager b.after.graph a.root.val :: builtGroupTerms b = p.terms :: ps.map Plan.terms
      exact congrArg₂ List.cons ((stable_terms b.frozen a.root).trans (head s)) (tail a.after)

def runPlan (p : Plan) : RustLinearForm.LinearForm :=
  let built := compile p emptyCursor
  flattenMemo built.after.graph built.root

theorem runPlan_terms (p : Plan) : runPlan p = render p.terms := by
  simp only [runPlan,flatten_memo_correct,flattenEager]
  exact congrArg render (compile_terms p emptyCursor)

def termSet (a : List Reg) : Finset Reg := a.toFinset.erase .null

theorem termSet_mem (a : List Reg) (r : Reg) :
    r ∈ termSet a ↔ r ≠ .null ∧ r ∈ a := by simp [termSet,Finset.mem_erase]

theorem termSet_append (a b : List Reg) : termSet (a ++ b) = termSet a ∪ termSet b := by
  ext r
  simp only [termSet_mem,List.mem_append,Finset.mem_union,and_or_left]

theorem termSet_then (a : List Reg) (tail : Reg) :
    termSet (a.map (thenReg · tail)) = attachTail (termSet a) tail := by
  ext r
  simp only [termSet_mem,List.mem_map,attach_mem]
  constructor
  · rintro ⟨live,q,hq,e⟩
    have notNull : q ≠ .null := by
      rintro rfl
      exact live ((then_null_left tail).symm.trans e).symm
    exact ⟨live,q,⟨notNull,hq⟩,e⟩
  · rintro ⟨live,q,⟨_,hq⟩,e⟩
    exact ⟨live,q,hq,e⟩

theorem render_terms (rs : List Reg) : render (termSet rs) = RustLinearForm.canonical rs := by
  apply RustLinearForm.form_unique _ _
    (render_canonical _ (by simp [termSet])) (RustLinearForm.canonical_form _)
  ext r
  simp only [List.mem_toFinset,render_mem,termSet_mem,RustLinearForm.mem_canonical,and_comm]

abbrev Row := NormalReg × Plan

def suffixTerm (rs : List Row) : NormalReg :=
  ⟨Reg.mkConcat (rs.map (fun e => e.1.val)), by
    apply Reg.mkConcat_normal
    intro r hr
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
    exact row.1.property⟩

def concatPlan : List Row → Plan
  | [] => .empty
  | (r,p) :: rs =>
      let head := Plan.thenAll p (suffixTerm rs)
      if nullable r.val then .union head (concatPlan rs) else head

theorem norm_concat_children (rs : List Reg) (ok : (Reg.concat rs).Normal) :
    ∀ r ∈ rs, r.Normal := by cases ok with | concat _ h _ => exact h

theorem norm_alt_children (rs : List Reg) (ok : (Reg.alt rs).Normal) :
    ∀ r ∈ rs, r.Normal := by cases ok with | alt _ _ _ h _ => exact h

theorem norm_star_body (r : Reg) (ok : r.star.Normal) : r.Normal := by
  cases ok with | star h _ => exact h

mutual
  /-- Production partial derivative plan, retaining union, multi-union and
  pending concatenation until the DAG walk. -/
  def termPlan (c : Scalar) (r : Reg) (ok : r.Normal) : Plan :=
    match r with
    | .null | .eps => .empty
    | .atom ranges => if Reg.label ranges c then .leaf ⟨.eps,Reg.Normal.eps⟩ else .empty
    | .concat rs => concatPlan (termRows c rs (norm_concat_children rs ok))
    | .alt rs => .many ((termRows c rs (norm_alt_children rs ok)).map Prod.snd)
    | .star body => .thenAll (termPlan c body (norm_star_body body ok)) ⟨.star body,ok⟩
  termination_by sizeOf r
  decreasing_by all_goals simp_wf

  def termRows (c : Scalar) (rs : List Reg) (normal : ∀ r ∈ rs, r.Normal) : List Row :=
    match rs with
    | [] => []
    | r :: rs =>
        let h := normal r List.mem_cons_self
        (⟨r,h⟩,termPlan c r h) :: termRows c rs (fun t ht => normal t (List.mem_cons_of_mem _ ht))
  termination_by sizeOf rs
  decreasing_by all_goals simp_wf <;> omega
end

def RowsExact (c : Scalar) (rows : List Row) (rs : List Reg) : Prop :=
  List.Forall₂ (fun row r => row.1.val = r ∧ row.2.terms = termSet (RustLinearForm.rawPartial c r)) rows rs

theorem row_keys (c : Scalar) (rows : List Row) (rs : List Reg) (h : RowsExact c rows rs) :
    rows.map (fun e => e.1.val) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.1,ih]

theorem row_terms (c : Scalar) (rows : List Row) (rs : List Reg) (h : RowsExact c rows rs) :
    rows.map (fun e => e.2.terms) = rs.map (fun r => termSet (RustLinearForm.rawPartial c r)) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.2,ih]

theorem termSet_flatMap (rs : List Reg) (f : Reg → List Reg) :
    termSet (rs.flatMap f) = unionResults (rs.map (termSet ∘ f)) := by
  induction rs with
  | nil => simp [termSet,unionResults]
  | cons r rs ih =>
      simp only [List.flatMap_cons,termSet_append,List.map_cons,unionResults,List.foldr_cons,
        Function.comp_apply]
      change _ = termSet (f r) ∪ unionResults (rs.map (termSet ∘ f))
      rw [ih]

theorem concatPlan_correct (c : Scalar) (rows : List Row) (rs : List Reg)
    (h : RowsExact c rows rs) :
    (concatPlan rows).terms =
      termSet (RustLinearForm.concatPartial (rs.map (fun r => (r,RustLinearForm.rawPartial c r)))) := by
  induction h with
  | nil => simp [concatPlan,Plan.terms,RustLinearForm.concatPartial,termSet]
  | @cons row r rows rs hh rest ih =>
      obtain ⟨r',node⟩ := row
      have tail := row_keys c rows rs rest
      change r'.val = r ∧ node.terms = termSet (RustLinearForm.rawPartial c r) at hh
      by_cases useRest : nullable r = true
      · simp [concatPlan,Plan.terms,hh.1,hh.2,suffixTerm,tail,useRest,
          RustLinearForm.concatPartial,List.map_map,Function.comp_def,termSet_append,termSet_then,ih]
      · simp [concatPlan,Plan.terms,hh.1,hh.2,suffixTerm,tail,useRest,
          RustLinearForm.concatPartial,List.map_map,Function.comp_def,termSet_then]

theorem termPlan_correct (c : Scalar) (r : Reg) (h : r.Normal) :
    (termPlan c r h).terms = termSet (RustLinearForm.rawPartial c r) := by
  revert h
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ h, RowsExact c (termRows c rs h) rs) with
  | null | eps => intro h; simp [termPlan,Plan.terms,RustLinearForm.rawPartial,termSet]
  | atom ranges =>
      intro h
      cases eq : Reg.label ranges c <;> simp [termPlan,Plan.terms,RustLinearForm.rawPartial,eq,termSet]
  | concat rs ih =>
      intro h
      simpa only [termPlan,RustLinearForm.rawPartial] using
        concatPlan_correct c _ rs (ih (norm_concat_children rs h))
  | alt rs ih =>
      intro h
      rw [termPlan,Plan.terms,RustLinearForm.rawPartial,termSet_flatMap,List.map_map]
      exact congrArg unionResults (row_terms c _ rs (ih (norm_alt_children rs h)))
  | star r ih =>
      intro h
      simp only [termPlan,Plan.terms,RustLinearForm.rawPartial,termSet_then,ih]
  | nil => simp only [termRows,RowsExact]; exact .nil
  | cons r rs ihr ihs =>
      rename_i h
      simp only [termRows,RowsExact]
      exact .cons ⟨rfl,ihr (h r List.mem_cons_self)⟩
        (ihs (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem rows_exact (c : Scalar) (rs : List Reg) (h : ∀ r ∈ rs, r.Normal) :
    RowsExact c (termRows c rs h) rs := by
  induction rs with
  | nil => simp only [termRows,RowsExact]; exact .nil
  | cons r rs ih =>
      simp only [termRows,RowsExact]
      exact .cons ⟨rfl,termPlan_correct c r (h r List.mem_cons_self)⟩
        (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

def formPlan (c : Scalar) (form : NormalForm) : Plan :=
  .many ((termRows c form.val form.property).map Prod.snd)

theorem formPlan_correct (c : Scalar) (form : NormalForm) :
    (formPlan c form).terms = termSet (form.val.flatMap (RustLinearForm.rawPartial c)) := by
  rw [formPlan,Plan.terms,termSet_flatMap,List.map_map]
  exact congrArg unionResults (row_terms c _ form.val (rows_exact c form.val form.property))

def lazyVector (c : Scalar) (form : NormalForm) : RustLinearForm.LinearForm :=
  runPlan (formPlan c form)

theorem lazyVector_eq (c : Scalar) (form : NormalForm) :
    lazyVector c form = RustLinearForm.step c form.val := by
  rw [lazyVector,runPlan_terms,formPlan_correct,render_terms]
  rfl

def nextForm (c : Scalar) (form : NormalForm) : NormalForm :=
  ⟨lazyVector c form, by
    intro r hr
    rw [lazyVector_eq] at hr
    have raw := ((RustLinearForm.mem_canonical r _).mp hr).1
    obtain ⟨v,hv,derived⟩ := List.mem_flatMap.mp raw
    exact RustLinearForm.rawPartial_normal c v (form.property v hv) r derived⟩

private theorem raw_concat_uniform (a b : Scalar) (rs : List Reg)
    (kids : ∀ r ∈ rs,
      (∀ label ∈ firstSets r, Reg.label label a = Reg.label label b) →
      RustLinearForm.rawPartial a r = RustLinearForm.rawPartial b r)
    (same : ∀ label ∈ concatSets (rs.map (fun r => (r,firstSets r))),
      Reg.label label a = Reg.label label b) :
    RustLinearForm.concatPartial (rs.map (fun r => (r,RustLinearForm.rawPartial a r))) =
      RustLinearForm.concatPartial (rs.map (fun r => (r,RustLinearForm.rawPartial b r))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons,concatSets] at same
      have head := kids r List.mem_cons_self (fun l hl => same l (List.mem_append_left _ hl))
      simp only [List.map_cons,RustLinearForm.concatPartial,List.map_map,Function.comp_def,head]
      by_cases e : nullable r = true
      · simp only [ite_eq_left e]
        congr 1
        apply ih (fun r hr => kids r (List.mem_cons_of_mem _ hr))
        intro l hl
        exact same l (List.mem_append_right _ (by simpa only [ite_eq_left e] using hl))
      · simp only [ite_eq_right e]

private theorem flatMap_congr_mem {α β : Type} (f g : α → List β) (rs : List α)
    (h : ∀ r ∈ rs, f r = g r) : rs.flatMap f = rs.flatMap g := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.flatMap_cons,h r List.mem_cons_self,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem raw_uniform (a b : Scalar) (r : Reg)
    (h : ∀ label ∈ firstSets r, Reg.label label a = Reg.label label b) :
    RustLinearForm.rawPartial a r = RustLinearForm.rawPartial b r := by
  revert h
  induction r using Reg.rec
      (motive_2 := fun rs => ∀ r ∈ rs,
        (∀ label ∈ firstSets r, Reg.label label a = Reg.label label b) →
        RustLinearForm.rawPartial a r = RustLinearForm.rawPartial b r) with
  | null | eps => intro _; simp only [RustLinearForm.rawPartial]
  | atom ranges =>
      intro h
      have same := h ranges (by simp only [firstSets,List.mem_singleton])
      simp only [RustLinearForm.rawPartial,same]
  | concat rs ih =>
      intro h
      simp only [RustLinearForm.rawPartial]
      apply raw_concat_uniform a b rs ih
      simp only [firstSets] at h
      exact h
  | alt rs ih =>
      intro h
      simp only [RustLinearForm.rawPartial]
      apply flatMap_congr_mem
      intro r hr
      apply ih r hr
      intro l hl
      exact h l (by simpa only [firstSets,List.mem_flatMap] using ⟨r,hr,hl⟩)
  | star r ih =>
      intro h
      simp only [firstSets] at h
      simp only [RustLinearForm.rawPartial,ih h]
  | nil => rename_i r hr h; cases hr
  | cons r rs ih it =>
      rename_i q h same
      rcases List.mem_cons.mp h with rfl | hq
      · exact ih same
      · exact it q hq same

def formLabels (r : NormalForm) : List (List Interval) :=
  r.val.flatMap firstSets

theorem next_uniform (r : NormalForm) (a b : Scalar)
    (h : ∀ l ∈ formLabels r, Reg.label l a = Reg.label l b) :
    nextForm a r = nextForm b r := by
  apply Subtype.ext
  simp only [nextForm,lazyVector_eq,RustLinearForm.step]
  congr 1
  apply flatMap_congr_mem
  intro q hq
  apply raw_uniform
  intro l hl
  exact h l (List.mem_flatMap.mpr ⟨q,hq,hl⟩)

theorem nullable_form (r : NormalForm) :
    r.val.any nullable = true ↔ [] ∈ RustLinearForm.denote r.val := by
  simp only [List.any_eq_true,RustLinearForm.mem_denote,nullable_correct]

theorem next_correct (r : NormalForm) (c : Scalar) :
    RustLinearForm.denote (nextForm c r).val = leftQuotient c (RustLinearForm.denote r.val) := by
  simp only [nextForm,lazyVector_eq,RustLinearForm.step_correct]

theorem omitted_form (r : NormalForm) (c : Scalar)
    (h : ∀ l ∈ formLabels r, Reg.label l c = false) :
    RustLinearForm.denote (nextForm c r).val = 0 := by
  rw [next_correct]
  ext w
  simp only [mem_leftQuotient,RustLinearForm.mem_denote,Language.notMem_zero]
  constructor
  · rintro ⟨d,hd,possible⟩
    have empty := firstSets_exhaustive c d (fun l hl => h l (List.mem_flatMap.mpr ⟨d,hd,hl⟩))
    have hit : w ∈ leftQuotient c d.denote := possible
    rw [empty] at hit
    exact Language.notMem_zero _ hit
  · exact False.elim

abbrev Key := NormalForm × NormalForm

def advance (key : Key) (c : Scalar) : Key := (nextForm c key.1,nextForm c key.2)

def emptyForm : NormalForm := ⟨[],fun _ h => by cases h⟩

theorem empty_absorbs (c : Scalar) : nextForm c emptyForm = emptyForm := by
  apply Subtype.ext
  simp [nextForm,lazyVector_eq,emptyForm,RustLinearForm.step,RustLinearForm.canonical]

def classification (q : Query) (key : Key) : Option Relation :=
  let l := key.1.val.any nullable
  let r := key.2.val.any nullable
  match q with
  | .single => if l then some .inLanguage else none
  | .product .overlap => if l && r then some .inBoth else none
  | .product .inclusion => if l && !r then some .leftOnly else none
  | .product .equivalence =>
      match l,r with
      | true,false => some .leftOnly
      | false,true => some .rightOnly
      | _,_ => none

def Target (q : Query) (key : Key) (w : List Scalar) : Prop :=
  match q with
  | .single => w ∈ RustLinearForm.denote key.1.val
  | .product k => w ∈ RustNfaBackend.relationLanguage k
      (RustLinearForm.denote key.1.val) (RustLinearForm.denote key.2.val)

theorem classifies (q : Query) (key : Key) :
    (∃ r, classification q key = some r) ↔ Target q key [] := by
  have left := nullable_form key.1
  have right := nullable_form key.2
  cases q with
  | single =>
      change _ ↔ [] ∈ RustLinearForm.denote key.1.val
      rw [← left]
      cases e : key.1.val.any nullable <;> simp [classification,e]
  | product k =>
      cases k
      · change _ ↔ [] ∈ RustLinearForm.denote key.1.val ∧ [] ∈ RustLinearForm.denote key.2.val
        rw [← left,← right]
        cases a : key.1.val.any nullable <;> cases b : key.2.val.any nullable <;>
          simp [classification,a,b]
      · change _ ↔ [] ∈ RustLinearForm.denote key.1.val ∧ [] ∉ RustLinearForm.denote key.2.val
        rw [← left,← right]
        cases a : key.1.val.any nullable <;> cases b : key.2.val.any nullable <;>
          simp [classification,a,b]
      · change _ ↔ ([] ∈ RustLinearForm.denote key.1.val ∧ [] ∉ RustLinearForm.denote key.2.val) ∨
          ([] ∈ RustLinearForm.denote key.2.val ∧ [] ∉ RustLinearForm.denote key.1.val)
        rw [← left,← right]
        cases a : key.1.val.any nullable <;> cases b : key.2.val.any nullable <;>
          simp [classification,a,b]

theorem consumes (q : Query) (key : Key) (c : Scalar) (w : List Scalar) :
    Target q (advance key c) w ↔ Target q key (c :: w) := by
  have l : w ∈ RustLinearForm.denote (nextForm c key.1).val ↔
      c :: w ∈ RustLinearForm.denote key.1.val := by rw [next_correct]; rfl
  have r : w ∈ RustLinearForm.denote (nextForm c key.2).val ↔
      c :: w ∈ RustLinearForm.denote key.2.val := by rw [next_correct]; rfl
  cases q with
  | single => exact l
  | product k =>
      cases k
      · exact and_congr l r
      · exact and_congr l (not_congr r)
      · exact or_congr (and_congr l (not_congr r)) (and_congr r (not_congr l))

def skip (q : Query) (key : Key) : Bool :=
  match q with
  | .single => key.1.val.isEmpty
  | .product k => deadEnd k key.1.val.isEmpty key.2.val.isEmpty

theorem empty_language (r : NormalForm) (h : r.val.isEmpty = true) :
    RustLinearForm.denote r.val = 0 := by
  have eq := List.isEmpty_iff.mp h
  simp [eq,RustLinearForm.denote,PublicAst.unionLanguages]

theorem prunes (q : Query) (key : Key) (h : skip q key = true) :
    ∀ w, ¬ Target q key w := by
  intro w
  cases q with
  | single =>
      change w ∉ RustLinearForm.denote key.1.val
      rw [empty_language _ h]
      exact Language.notMem_zero w
  | product k =>
      have empty := prune_safe k _ _ _ _ (empty_language key.1) (empty_language key.2) h
      change w ∉ RustNfaBackend.relationLanguage k _ _
      rw [empty]
      exact fun h => h

def labels (q : Query) (key : Key) :=
  match q with
  | .single => formLabels key.1
  | .product _ => formLabels key.1 ++ formLabels key.2

def outgoing (q : Query) (key : Key) := RustDerivativeSearch.symbolic (labels q key)

theorem symbolic_cover (q : Query) (key : Key) (c : Scalar) (w : List Scalar)
    (unary : q = .single → key.2 = emptyForm) (target : Target q (advance key c) w) :
    ∃ a ∈ outgoing q key, a.val ≤ c.val ∧ advance key a = advance key c := by
  by_cases live : ∃ s ∈ labels q key, Reg.label s c = true
  · obtain ⟨a,ha,le,same⟩ := RustDerivativeSearch.representative_sound _ _ live
    refine ⟨a,ha,le,Prod.ext ?_ ?_⟩
    · apply next_uniform
      intro l hl
      cases q with
      | single => exact same l hl
      | product _ => exact same l (List.mem_append_left _ hl)
    · cases q with
      | single =>
          simp only [advance, unary rfl,empty_absorbs]
      | product _ =>
          apply next_uniform
          exact fun l hl => same l (List.mem_append_right _ hl)
  · have miss (s) (hs : s ∈ labels q key) : Reg.label s c = false :=
      Bool.eq_false_iff.mpr (fun h => live ⟨s,hs,h⟩)
    cases q with
    | single =>
        change w ∈ RustLinearForm.denote (nextForm c key.1).val at target
        rw [omitted_form _ _ miss] at target
        exact False.elim (Language.notMem_zero w target)
    | product k =>
        have a := omitted_form key.1 c (fun s hs => miss s (List.mem_append_left _ hs))
        have b := omitted_form key.2 c (fun s hs => miss s (List.mem_append_right _ hs))
        have empty := prune_safe k _ _ true true (fun _ => a) (fun _ => b) (by cases k <;> rfl)
        change w ∈ RustNfaBackend.relationLanguage k (RustLinearForm.denote (nextForm c key.1).val)
          (RustLinearForm.denote (nextForm c key.2).val) at target
        rw [empty] at target
        cases target

instance : RustDerivativeSearch.Fifo.Ops Key where
  advance := advance
  classify := classification
  dead := skip
  successors := outgoing
  sorted := fun q key => RustDerivativeSearch.symbolic_sorted (labels q key)
  target := Target
  unarySafe := fun key => key.2 = emptyForm

instance : RustDerivativeSearch.Fifo.LawfulOps Key where
  classifies := classifies
  steps := consumes
  prunes := prunes
  covers := symbolic_cover
  preserve_unary := by
    intro k c h
    change k.2 = emptyForm at h
    change (nextForm c k.2) = emptyForm
    rw [h,empty_absorbs]

noncomputable def normalForms (terms : Finset Reg) (basis : RustLinearForm.Basis terms) :
    Finset NormalForm :=
  (RustLinearForm.forms terms).attach.image (fun f =>
    ⟨f.val,fun r hr => basis.well r (((RustLinearForm.forms_spec _ _).mp f.property).2
      (List.mem_toFinset.mpr hr))⟩)

theorem normalForms_mem (terms : Finset Reg) (basis : RustLinearForm.Basis terms) (f : NormalForm) :
    f ∈ normalForms terms basis ↔ f.val ∈ RustLinearForm.forms terms := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact a.property
  · intro h
    refine Finset.mem_image.mpr ⟨⟨f.val,h⟩,Finset.mem_attach _ _,?_⟩
    exact Subtype.ext rfl

theorem normalForms_step (terms : Finset Reg) (basis : RustLinearForm.Basis terms)
    (f : NormalForm) (h : f ∈ normalForms terms basis) (c : Scalar) :
    nextForm c f ∈ normalForms terms basis := by
  apply (normalForms_mem terms basis _).mpr
  have original := (normalForms_mem terms basis f).mp h
  have subset := ((RustLinearForm.forms_spec terms f.val).mp original).2
  simp only [nextForm,lazyVector_eq]
  exact (RustLinearForm.forms_spec terms _).mpr ⟨RustLinearForm.canonical_form _,
    RustLinearForm.step_subset_basis basis f.val subset c⟩

theorem normalForms_card (terms : Finset Reg) (basis : RustLinearForm.Basis terms) :
    (normalForms terms basis).card ≤ 2 ^ terms.card :=
  Finset.card_image_le.trans (by rw [Finset.card_attach]; exact RustLinearForm.forms_card terms)

def initialForm (r : Reg) (h : r.Normal) : NormalForm :=
  ⟨RustLinearForm.canonical [r], fun _ hq =>
    (List.mem_singleton.mp ((RustLinearForm.mem_canonical _ _).mp hq).1).symm ▸ h⟩

theorem initialForm_denote (r : Reg) (h : r.Normal) :
    RustLinearForm.denote (initialForm r h).val = r.denote := by
  change RustLinearForm.denote (RustLinearForm.canonical [r]) = r.denote
  rw [RustLinearForm.canonical_denote]
  simp [RustLinearForm.denote,PublicAst.unionLanguages]

def sourceForm (r : RustAstAdapter.Expr) : NormalForm :=
  initialForm (Reg.fromExpr r) (Reg.fromExpr_normal r)

def sourceStart (q : Query) (r t : RustAstAdapter.Expr) : Key :=
  match q with
  | .single => (sourceForm r,emptyForm)
  | .product _ => (sourceForm r,sourceForm t)

theorem sourceForm_space (r : RustAstAdapter.Expr) :
    ∃ (ts : Finset Reg) (basis : RustLinearForm.Basis ts), sourceForm r ∈ normalForms ts basis := by
  obtain ⟨terms,basis,_,h,_,_⟩ :=
    RustLinearForm.production_support_finite (Reg.fromExpr r) (Reg.fromExpr_normal r)
  exact ⟨terms,basis,(normalForms_mem terms basis _).mpr h⟩

theorem source_space (q : Query) (r t : RustAstAdapter.Expr) :
    ∃ space : Finset Key, RustDerivativeSearch.Fifo.ClosedSpace (sourceStart q r t) space := by
  obtain ⟨a,ba,ha⟩ := sourceForm_space r
  let A := normalForms a ba
  cases q with
  | single =>
      refine ⟨A ×ˢ {emptyForm}, ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_singleton_self _⟩,?_⟩⟩
      intro k hk c
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hk
      have e := Finset.mem_singleton.mp hr
      refine Finset.mem_product.mpr ⟨normalForms_step a ba k.1 hl c,?_⟩
      change nextForm c k.2 ∈ ({emptyForm} : Finset NormalForm)
      rw [e,empty_absorbs]
      exact Finset.mem_singleton_self _
  | product q =>
      obtain ⟨b,bb,hb⟩ := sourceForm_space t
      let B := normalForms b bb
      refine ⟨A ×ˢ B,⟨Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩⟩
      intro k hk c
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hk
      exact Finset.mem_product.mpr
        ⟨normalForms_step a ba k.1 hl c,normalForms_step b bb k.2 hr c⟩

/-- An allocated term-cache entry identifies a frozen graph node for a
specific residual and character. Reusing it preserves exact term sets,
even when a later query edge has extended the graph. -/
theorem reuse_term (before after : Cursor) (stable : Stable before after)
    (id : Fin before.next) (r : NormalReg) (c : Scalar)
    (entry : eager before.graph id.val = (termPlan c r.val r.property).terms) :
    flattenMemo after.graph id.val = RustLinearForm.partialVector c r.val := by
  rw [flatten_memo_correct,flattenEager,stable_terms stable id,entry,
    termPlan_correct,render_terms]
  rfl

theorem cache_form (hash : NormalForm × Scalar → UInt64)
    (cache : List (RustResidualCache.Entry (NormalForm × Scalar) NormalForm))
    (ok : RustResidualCache.Valid hash (fun p => nextForm p.2 p.1) cache)
    (r : NormalForm) (c : Scalar) :
    let found := RustResidualCache.memo hash (fun p => nextForm p.2 p.1) (r,c) cache
    found.1 = nextForm c r ∧ RustResidualCache.Valid hash (fun p => nextForm p.2 p.1) found.2 :=
  RustResidualCache.cache_transparency hash (fun p => nextForm p.2 p.1) (r,c) cache ok

theorem source_target (q : Query) (r t : RustAstAdapter.Expr) (w : List Scalar) :
    Target q (sourceStart q r t) w ↔ RustDerivativeSearch.SourceTarget q r t w := by
  cases q <;> simp [Target,sourceStart,sourceForm,RustDerivativeSearch.SourceTarget,
    initialForm_denote,Reg.fromExpr_correct]

def run (q : Query) (r t : RustAstAdapter.Expr) (limits : Limits) :
    RustDerivativeSearch.Fifo.Report Key :=
  RustDerivativeSearch.Fifo.run q (sourceStart q r t) limits

/-- The source-shaped Antimirov FIFO search uses the actual lazy DAG
transition. Its results agree with the AST languages and its first witness
is global scalar shortlex. Exact linear-form support bounds the visited
space. Clock observations remain an explicit premise of completeness. -/
theorem backend_contract (q : Query) (r t : RustAstAdapter.Expr) (limits : Limits) :
    let key := sourceStart q r t
    let out := run q r t limits
    (∀ id rel, out.stop = .found id rel → ∃ w,
      RustDerivativeSearch.Fifo.reconstruct out.arena out.arena.nodes.length id = some w ∧
        RustDerivativeSearch.SourceTarget q r t w ∧
        ∀ v, RustDerivativeSearch.SourceTarget q r t v → Shortlex w v) ∧
    (out.stop = .exhausted → ∀ w, ¬ RustDerivativeSearch.SourceTarget q r t w) ∧
    (∃ space : Finset Key, RustDerivativeSearch.Fifo.ClosedSpace key space ∧
      (space.card ≤ limits.maxStates → RustDerivativeSearch.Fifo.LiveClock limits →
        out.stop.definitive)) := by
  let start := sourceStart q r t
  have unary : q = .single → start.2 = emptyForm := by rintro rfl; rfl
  refine ⟨?_,?_,?_⟩
  · intro id rel done
    obtain ⟨w,hw,v,small⟩ :=
      RustDerivativeSearch.Fifo.found_minimal q start limits unary id rel done
    exact ⟨w,hw,(source_target q r t w).mp v,fun v hv => small v ((source_target q r t v).mpr hv)⟩
  · intro done w hw
    exact RustDerivativeSearch.Fifo.exhausted_no_witness q start limits unary done w
      ((source_target q r t w).mpr hw)
  · obtain ⟨space,closed⟩ := source_space q r t
    exact ⟨space,closed,RustDerivativeSearch.Fifo.run_definitive q start space closed limits⟩

end RegexRel.RustAntimirovSearch
