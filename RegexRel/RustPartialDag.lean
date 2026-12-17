module

public import RegexRel.RustLinearForm

@[expose] public section

namespace RegexRel.RustPartialDag

open RustResidualAlgebra RustDerivativeCarrier

/-- Numeric allocation identities. Every reference points below its owner.
A multi-union is represented by one ID, regardless of how many children
it contains. The bounds forbid cycles in a shared subgraph. -/
inductive Op (id : Nat) where
  | empty
  | leaf (r : Reg) (normal : r.Normal)
  | union (left right : Fin id)
  | many (children : List (Fin id))
  | thenAll (child : Fin id) (tail : Reg) (normal : tail.Normal)

abbrev Dag := (id : Nat) → Op id

def attachTail (rs : Finset Reg) (tail : Reg) : Finset Reg :=
  (rs.image (thenReg · tail)).erase .null

theorem attach_mem (rs : Finset Reg) (t p : Reg) :
    p ∈ attachTail rs t ↔ p ≠ .null ∧ ∃ q ∈ rs, thenReg q t = p := by
  simp only [attachTail,Finset.mem_erase,Finset.mem_image]

theorem attach_empty (t : Reg) : attachTail ∅ t = ∅ := by
  simp [attachTail]

theorem attach_union (a b : Finset Reg) (t : Reg) :
    attachTail (a ∪ b) t = attachTail a t ∪ attachTail b t := by
  ext p
  simp only [attach_mem,Finset.mem_union]
  constructor
  · rintro ⟨live,q,hq | hq,e⟩
    · exact Or.inl ⟨live,q,hq,e⟩
    · exact Or.inr ⟨live,q,hq,e⟩
  · rintro (⟨live,q,hq,e⟩ | ⟨live,q,hq,e⟩)
    · exact ⟨live,q,Or.inl hq,e⟩
    · exact ⟨live,q,Or.inr hq,e⟩

theorem tail_assoc (r a b : Reg) (nr : r.Normal) (na : a.Normal) (nb : b.Normal) :
    thenReg (thenReg r a) b = thenReg r (thenReg a b) := by
  by_cases noA : a = .null
  · subst a; simp [then_null_right,then_null_left]
  by_cases noB : b = .null
  · subst b; simp [then_null_right]
  rw [then_flat a b noA noB]
  have h := then_pack_append r nr (factors a) (factors b)
    (factors_clean a na noA) (factors_clean b nb noB)
  simpa only [pack_factors a na,pack_factors b nb] using h

theorem attach_compose (rs : Finset Reg) (a b : Reg)
    (good : ∀ r ∈ rs, r.Normal) (na : a.Normal) (nb : b.Normal) :
    attachTail (attachTail rs a) b = attachTail rs (thenReg a b) := by
  ext r
  simp only [attach_mem]
  constructor
  · rintro ⟨live,q,⟨lq,p,hp,e⟩,result⟩
    exact ⟨live,p,hp,(tail_assoc p a b (good p hp) na nb).symm.trans
      ((congrArg (thenReg · b) e).trans result)⟩
  · rintro ⟨live,p,hp,e⟩
    have e' := (tail_assoc p a b (good p hp) na nb).trans e
    have inner : thenReg p a ≠ .null := by
      intro z
      rw [z,then_null_left] at e'
      exact live e'.symm
    exact ⟨live,thenReg p a,⟨inner,p,hp,rfl⟩,e'⟩

theorem attach_eps (rs : Finset Reg) (good : ∀ r ∈ rs, r.Normal)
    (live : .null ∉ rs) : attachTail rs .eps = rs := by
  ext p
  rw [attach_mem]
  constructor
  · rintro ⟨_,q,hq,e⟩
    rw [then_eps_right q (good q hq)] at e
    exact e ▸ hq
  · intro hp
    refine ⟨fun e => live (e ▸ hp),p,hp,then_eps_right p (good p hp)⟩

def unionResults (rs : List (Finset Reg)) : Finset Reg :=
  rs.foldr (· ∪ ·) ∅

theorem unionResults_mem (rs : List (Finset Reg)) (p : Reg) :
    p ∈ unionResults rs ↔ ∃ r ∈ rs, p ∈ r := by
  induction rs with
  | nil => simp [unionResults]
  | cons r rs ih =>
      simp only [unionResults,List.foldr_cons,Finset.mem_union]
      change (p ∈ r ∨ p ∈ unionResults rs) ↔ _
      rw [ih]
      constructor
      · rintro (one | ⟨x,hx,hp⟩)
        · exact ⟨r,List.mem_cons_self,one⟩
        · exact ⟨x,List.mem_cons_of_mem _ hx,hp⟩
      · rintro ⟨q,hq,hit⟩
        rcases List.mem_cons.mp hq with rfl | rest
        · exact Or.inl hit
        · exact Or.inr ⟨q,rest,hit⟩

theorem attach_unionResults (rs : List (Finset Reg)) (tail : Reg) :
    attachTail (unionResults rs) tail = unionResults (rs.map (attachTail · tail)) := by
  induction rs with
  | nil => exact attach_empty tail
  | cons r rs ih =>
      change attachTail (r ∪ unionResults rs) tail =
        attachTail r tail ∪ unionResults (rs.map (attachTail · tail))
      rw [attach_union,ih]

/-- Eager finite term sets preserve all distinctions of structural keys.
Each actual shared ID is unfolded as many times as its incoming references. -/
def eager (g : Dag) (i : Nat) : Finset Reg :=
  match g i with
  | .empty => ∅
  | .leaf r _ => if r = .null then ∅ else {r}
  | .union a b => eager g a.val ∪ eager g b.val
  | .many group => unionResults (group.map (fun j => eager g j.val))
  | .thenAll j tail _ => attachTail (eager g j.val) tail
termination_by i
decreasing_by all_goals exact Fin.isLt _

theorem eager_good (g : Dag) (i : Nat) :
    .null ∉ eager g i ∧ ∀ r ∈ eager g i, r.Normal := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      rw [eager]
      cases shape : g i with
      | empty => simp
      | leaf r hr =>
        by_cases empty : r = .null
        · simp [empty]
        · simp only [ite_eq_right empty,Finset.mem_singleton,forall_eq]
          exact ⟨Ne.symm empty,hr⟩
      | union a b =>
        have h1 := ih a.val a.isLt
        have h2 := ih b.val b.isLt
        exact ⟨fun h => (Finset.mem_union.mp h).elim h1.1 h2.1,
          fun r hr => (Finset.mem_union.mp hr).elim (h1.2 r) (h2.2 r)⟩
      | many group =>
        have found (r) (hr : r ∈ unionResults (group.map (fun j => eager g j.val))) :
            ∃ j : Fin i, r ∈ eager g j.val := by
          obtain ⟨rs,hrs,h⟩ := (unionResults_mem _ _).mp hr
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrs
          exact ⟨j,h⟩
        refine ⟨?_,?_⟩
        · intro h
          obtain ⟨j,hj⟩ := found _ h
          exact (ih j.val j.isLt).1 hj
        · intro r hr
          obtain ⟨j,hj⟩ := found _ hr
          exact (ih j.val j.isLt).2 r hj
      | thenAll j tail normal =>
        refine ⟨fun h => (attach_mem _ _ _).mp h |>.1 rfl, ?_⟩
        intro r hr
        obtain ⟨_,q,hq,rfl⟩ := (attach_mem _ _ _).mp hr
        exact then_normal ((ih j.val j.isLt).2 q hq) normal

def context (t : Reg) : Option Reg := if t = Reg.eps then none else some t

def queuedTail : Option Reg → Reg
  | none => .eps
  | some t => t

@[simp] theorem decode_context (t : Reg) : queuedTail (context t) = t := by
  by_cases e : t = .eps <;> simp [context,queuedTail,e]

theorem context_injective : Function.Injective context :=
  fun _ _ h => by simpa only [decode_context] using congrArg queuedTail h

structure Memo where
  entries : Finset (Nat × Option Reg)
  collected : Finset Reg

def Valid (g : Dag) (st : Memo) : Prop :=
  ∀ key ∈ st.entries, attachTail (eager g key.1) (queuedTail key.2) ⊆ st.collected

/-- Mark a visit when its completed contribution is available. All active
references descend, so returning to an unfinished node is impossible.
The specialized epsilon table is represented by the absent optional tail. -/
def walk (g : Dag) (i : Nat) (t : Reg) (state : Memo) : Memo :=
  if (i,context t) ∈ state.entries then state
  else
    let after : Memo :=
      match g i with
      | .empty => state
      | .leaf r _ =>
          let p := if t = Reg.eps then r else thenReg r t
          if p = Reg.null then state else {state with collected := insert p state.collected}
      | .union a b => walk g b.val t (walk g a.val t state)
      | .many group => group.foldl (fun st j => walk g j.val t st) state
      | .thenAll j tail _ => walk g j.val (if t = Reg.eps then tail else thenReg tail t) state
    {after with entries := insert (i,context t) after.entries}
termination_by i
decreasing_by all_goals exact Fin.isLt _

theorem leaf_push (r t : Reg) (hr : r.Normal) (st : Memo) :
    (let p := if t = Reg.eps then r else thenReg r t
     if p = Reg.null then st else {st with collected := insert p st.collected}).collected =
      st.collected ∪ attachTail (if r = .null then ∅ else {r}) t := by
  have eq : (if t = Reg.eps then r else thenReg r t) = thenReg r t := by
    by_cases e : t = .eps
    · subst t; simp [then_eps_right r hr]
    · exact ite_eq_right e
  rw [eq]
  by_cases dead : r = .null
  · subst r; simp [then_null_left,attach_empty]
  · by_cases gone : thenReg r t = .null
    · simp [gone,dead,attachTail]
    · ext output
      simp [gone,dead,attachTail,Finset.mem_insert,Finset.mem_erase,Finset.mem_union]
      constructor
      · intro h
        rcases h with rfl | h
        · exact Or.inr ⟨gone,rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨_,h⟩)
        · exact Or.inr h
        · exact Or.inl h

private theorem install_valid (g : Dag) (i : Nat) (t : Reg) (before after : Memo)
    (good : Valid g after) (all : after.collected = before.collected ∪ attachTail (eager g i) t) :
    Valid g {after with entries := insert (i,context t) after.entries} := by
  intro k hk r hr
  rcases Finset.mem_insert.mp hk with rfl | old
  · simp only [decode_context] at hr
    rw [all]
    exact Finset.mem_union_right _ hr
  · exact good k old hr

private theorem fold_push (g : Dag) (t : Reg) (state : Memo) (ids : List (Fin n))
    (ok : Valid g state)
    (h : ∀ j ∈ ids, ∀ st, Valid g st →
      Valid g (walk g j.val t st) ∧
        (walk g j.val t st).collected = st.collected ∪ attachTail (eager g j.val) t) :
    Valid g (ids.foldl (fun st j => walk g j.val t st) state) ∧
      (ids.foldl (fun st j => walk g j.val t st) state).collected =
        state.collected ∪ attachTail (unionResults (ids.map (fun j => eager g j.val))) t := by
  induction ids generalizing state with
  | nil => simp [unionResults,attach_empty,ok]
  | cons j js ih =>
      obtain ⟨checked,head⟩ := h j List.mem_cons_self state ok
      obtain ⟨valid,rest⟩ := ih (walk g j.val t state) checked
        (fun j hj => h j (List.mem_cons_of_mem _ hj))
      refine ⟨valid,?_⟩
      simp only [List.foldl_cons,List.map_cons]
      change _ = state.collected ∪ attachTail
        (eager g j.val ∪ unionResults (js.map (fun j => eager g j.val))) t
      rw [rest,head,attach_union,Finset.union_assoc]

theorem walk_correct (g : Dag) (i : Nat) (t : Reg) (ht : t.Normal) (state : Memo)
    (ok : Valid g state) :
    Valid g (walk g i t state) ∧
      (walk g i t state).collected = state.collected ∪ attachTail (eager g i) t := by
  induction i using Nat.strong_induction_on generalizing t state with
  | ind i ih =>
      rw [walk]
      by_cases hit : (i,context t) ∈ state.entries
      · simp only [ite_eq_left hit]
        have included := ok (i,context t) hit
        simp only [decode_context] at included
        exact ⟨ok,(Finset.union_eq_left.mpr included).symm⟩
      · simp only [ite_eq_right hit]
        let after : Memo :=
          match g i with
          | .empty => state
          | .leaf r _ =>
              let p := if t = Reg.eps then r else thenReg r t
              if p = Reg.null then state else {state with collected := insert p state.collected}
          | .union a b => walk g b.val t (walk g a.val t state)
          | .many group => group.foldl (fun st j => walk g j.val t st) state
          | .thenAll j tail _ => walk g j.val (if t = Reg.eps then tail else thenReg tail t) state
        have body :
            Valid g after ∧ after.collected = state.collected ∪ attachTail (eager g i) t := by
          dsimp only [after]
          rw [eager]
          cases h : g i with
          | empty => simp [attach_empty,ok]
          | leaf r nr =>
              refine ⟨?_,leaf_push r t nr state⟩
              by_cases e : (if t = Reg.eps then r else thenReg r t) = .null
              · simpa only [ite_eq_left e] using ok
              · simp only [ite_eq_right e]
                intro key hk p hp
                exact Finset.mem_insert_of_mem (ok key hk hp)
          | union a b =>
              have one := ih a.val a.isLt t ht state ok
              have two := ih b.val b.isLt t ht _ one.1
              refine ⟨two.1,?_⟩
              rw [two.2,one.2,attach_union,Finset.union_assoc]
          | many children =>
              exact fold_push g t state children ok (fun j _ s h => ih j.val j.isLt t ht s h)
          | thenAll j tail hn =>
              have eq : (if t = Reg.eps then tail else thenReg tail t) = thenReg tail t := by
                by_cases e : t = .eps
                · subst t; rw [ite_eq_left rfl,then_eps_right tail hn]
                · rw [ite_eq_right e]
              change Valid g (walk g j.val (if t = Reg.eps then tail else thenReg tail t) state) ∧
                (walk g j.val (if t = Reg.eps then tail else thenReg tail t) state).collected =
                  state.collected ∪ attachTail (attachTail (eager g j.val) tail) t
              rw [eq,attach_compose _ _ _ (eager_good g j.val).2 hn ht]
              exact ih j.val j.isLt _ (then_normal hn ht) state ok
        exact ⟨install_valid g i t state after body.1 body.2,body.2⟩

def SortOrder (a b : Reg) : Prop := a.ordered b = true

instance : DecidableRel SortOrder := fun a b =>
  inferInstanceAs (Decidable (a.ordered b = true))

instance : IsTrans Reg SortOrder :=
  ⟨Reg.ordered_trans⟩

instance : Std.Antisymm SortOrder :=
  ⟨fun _ _ => RustResidualCache.ordered_antisymm⟩

instance : Std.Total SortOrder where
  total a b := by simpa only [SortOrder, Bool.or_eq_true] using Reg.ordered_total a b

def render (rs : Finset Reg) : RustLinearForm.LinearForm := rs.sort SortOrder

theorem render_mem (rs : Finset Reg) (r : Reg) : r ∈ render rs ↔ r ∈ rs :=
  Finset.mem_sort SortOrder

theorem render_canonical (rs : Finset Reg) (h : .null ∉ rs) :
    RustLinearForm.Canonical (render rs) :=
  ⟨Finset.sort_nodup _ _, Finset.pairwise_sort rs SortOrder, fun hr => h ((render_mem _ _).mp hr)⟩

theorem render_union (a b : Finset Reg) (ha : .null ∉ a) (hb : .null ∉ b) :
    render (a ∪ b) = RustLinearForm.plus (render a) (render b) := by
  apply RustLinearForm.form_unique _ _ (render_canonical _ (by simp [ha,hb]))
    (RustLinearForm.canonical_form _)
  ext x
  simp only [List.mem_toFinset,render_mem,Finset.mem_union,
    RustLinearForm.mem_canonical,List.mem_append]
  exact ⟨fun h => ⟨h,fun e => (e ▸ h).elim ha hb⟩,And.left⟩

theorem render_then (a : Finset Reg) (tail : Reg) :
    render (attachTail a tail) = RustLinearForm.thenAll (render a) tail := by
  apply RustLinearForm.form_unique _ _
    (render_canonical _ (by simp [attachTail]))
    (RustLinearForm.canonical_form _)
  ext r
  simp only [List.mem_toFinset,render_mem,attach_mem,
    RustLinearForm.mem_canonical,List.mem_map,and_comm]

def flattenMemo (g : Dag) (root : Nat) : RustLinearForm.LinearForm :=
  render (walk g root .eps ⟨∅,∅⟩).collected

def flattenEager (g : Dag) (root : Nat) : RustLinearForm.LinearForm :=
  render (eager g root)

theorem flatten_memo_correct (g : Dag) (root : Nat) : flattenMemo g root = flattenEager g root := by
  have empty : Valid g ⟨∅,∅⟩ := fun k h => False.elim (Finset.notMem_empty k h)
  have computed := (walk_correct g root .eps Reg.Normal.eps ⟨∅,∅⟩ empty).2
  have rules := eager_good g root
  rw [attach_eps (eager g root) rules.2 rules.1] at computed
  simp only [flattenMemo,flattenEager,computed,Finset.empty_union]

theorem different_tails_different_visits (id : Nat) (a b : Reg) (different : a ≠ b) :
    (id,context a) ≠ (id,context b) :=
  fun same => different (context_injective (Prod.mk.inj same).2)

theorem epsilon_table_key (id : Nat) : (id,context .eps) = (id,none) := by
  simp [context]

/-- Lower IDs strictly decrease along every active reference. Memoizing on
entry, as in the source, cannot cause an unfinished reference to be skipped. -/
theorem active_descendant_not_ancestor {root descendant : Nat}
    (chain : List Nat) (h : (root :: chain ++ [descendant]).Pairwise (· > ·)) :
    descendant < root :=
  (List.pairwise_cons.mp h).1 descendant (List.mem_append_right _ List.mem_cons_self)

/-- Separate continuations of one shared node are both included, regardless
of sharing or the order of the two visits. -/
theorem revisit_with_two_contexts (g : Dag) (id : Nat) (x y : Reg) (nx : x.Normal) (ny : y.Normal)
    (st : Memo) (good : Valid g st) :
    (walk g id y (walk g id x st)).collected =
      st.collected ∪ (attachTail (eager g id) x ∪ attachTail (eager g id) y) := by
  obtain ⟨first,collect⟩ := walk_correct g id x nx st good
  rw [(walk_correct g id y ny _ first).2, collect, Finset.union_assoc]

end RegexRel.RustPartialDag
