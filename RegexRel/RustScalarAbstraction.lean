module

public import RegexRel.RustSourceIntegration
public import RegexRel.RustNfaCompile

@[expose] public section

namespace RegexRel.RustScalarAbstraction

open RustAstAdapter
open RustNfaCompile (SourceAdmissible)

variable {n : Nat}

def abstractExpr (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)) : Expr → Expr
  | .empty span =>
    match lookup (.empty span) with | some mark => .literal (code mark) span | none => .empty span
  | .literal value span =>
    match lookup (.literal value span) with | some mark => .literal (code mark) span | none => .literal value span
  | .charSet values span =>
    match lookup (.charSet values span) with | some mark => .literal (code mark) span | none => .charSet values span
  | .concat parts span =>
    match lookup (.concat parts span) with
    | some mark => .literal (code mark) span
    | none => .concat (parts.map (abstractExpr code lookup)) span
  | .alt branches span =>
    match lookup (.alt branches span) with
    | some mark => .literal (code mark) span
    | none => .alt (branches.map (abstractExpr code lookup)) span
  | .repeat body lo hi span =>
    match lookup (.repeat body lo hi span) with
    | some mark => .literal (code mark) span
    | none => .repeat (abstractExpr code lookup body) lo hi span
  | .anchorStart span =>
    match lookup (.anchorStart span) with | some mark => .literal (code mark) span | none => .anchorStart span
  | .anchorEnd span =>
    match lookup (.anchorEnd span) with | some mark => .literal (code mark) span | none => .anchorEnd span

def descend (transform : Expr → Expr) : Expr → Expr
  | .concat parts span => .concat (parts.map transform) span
  | .alt branches span => .alt (branches.map transform) span
  | .repeat body lo hi span => .repeat (transform body) lo hi span
  | source => source

theorem abstractExpr_shape (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)) (source : Expr) :
    abstractExpr code lookup source =
      match lookup source with
      | some mark => .literal (code mark) source.span
      | none => descend (abstractExpr code lookup) source := by
  cases source <;> simp only [abstractExpr, descend, Expr.span]

theorem root_span (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)) (source : Expr) :
    (abstractExpr code lookup source).span = source.span := by
  rw [abstractExpr_shape]
  cases lookup source
  · cases source <;> rfl
  · rfl

private theorem marker_denotation (code : Fin n → Scalar) (marker : Fin n) (span : Span) :
    (Expr.literal (code marker) span).denote =
    PublicAst.denote (CegarEncoding.scalarTest Atom.test code) (.atom (.inr marker)) := by
  ext word
  simp [Expr.denote, PublicAst.denote, CegarEncoding.scalarTest]

theorem abstract_language (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)) (source : Expr) :
    (abstractExpr code lookup source).denote =
      PublicAst.denote (CegarEncoding.scalarTest Atom.test code) (RustSourceAbstraction.abstract lookup source) := by
  induction source using Expr.rec
      (motive_2 := fun sources =>
        sources.map (fun source => (abstractExpr code lookup source).denote) =
          sources.map (fun source => PublicAst.denote (CegarEncoding.scalarTest Atom.test code)
            (RustSourceAbstraction.abstract lookup source))) with
  | empty span | anchorStart span | anchorEnd span =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing => simp only [RustSourceAbstraction.abstract, missing, descend, Expr.denote, PublicAst.denote]
  | literal value span =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing =>
      simp only [RustSourceAbstraction.abstract, missing, descend]
      simpa only [Expr.erase, PublicAst.denote, CegarEncoding.scalarTest] using (Expr.erase_test_denote (.literal value span)).symm
  | charSet set span =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing =>
      simp only [RustSourceAbstraction.abstract, missing, descend]
      simpa only [Expr.erase, PublicAst.denote, CegarEncoding.scalarTest] using (Expr.erase_test_denote (.charSet set span)).symm
  | concat parts span ih =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing =>
      simp only [RustSourceAbstraction.abstract, missing]
      simpa only [descend, Expr.denote, PublicAst.denote, List.map_map, Function.comp_def] using
        congrArg PublicAst.concatLanguages ih
  | alt branches span ih =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing =>
      simp only [RustSourceAbstraction.abstract, missing]
      simpa only [descend, Expr.denote, PublicAst.denote, List.map_map, Function.comp_def] using
        congrArg PublicAst.unionLanguages ih
  | «repeat» body lo hi span ih =>
    rw [abstractExpr_shape]
    split
    next marker found =>
      rw [RustSourceAbstraction.abstract_of_found lookup _ found]
      exact marker_denotation code marker span
    next missing =>
      simp only [RustSourceAbstraction.abstract, missing]
      cases hi <;> simp only [descend, Expr.denote, PublicAst.denote, ih]
  | nil => rfl
  | cons source sources head tail => simp only [List.map_cons, head, tail]

def materialize (code : Fin n → Scalar) (targets : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (source : Expr) : Expr :=
  abstractExpr code (RustSourceKey.lookup targets active order) source

theorem abstractExpr_denote (code : Fin n → Scalar) (targets : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (source : Expr) :
    (materialize code targets active order source).denote =
      (RustSourceIntegration.keyedLowered targets active order source).denote (CegarEncoding.scalarTest Atom.test code) := by
  unfold materialize RustSourceIntegration.keyedLowered RustSourceAbstraction.lowered
  rw [PublicAst.normalize_correct]
  exact abstract_language code _ source


private theorem plans_admitted (limit : Nat) (sources : List Expr) :
    (RustNfaCompile.plans limit sources).admitted = true ↔
      ∀ item ∈ sources, SourceAdmissible limit item := by
  induction sources with
  | nil => simp [RustNfaCompile.plans]
  | cons first rest ih =>
    simp only [RustNfaCompile.plans, Bool.and_eq_true, ih, List.forall_mem_cons, SourceAdmissible]

theorem abstractExpr_admissible (code : Fin n → Scalar) (lookup : Expr → Option (Fin n))
    (limit : Nat) (source : Expr) (checked : SourceAdmissible limit source) :
    SourceAdmissible limit (abstractExpr code lookup source) := by
  revert checked
  induction source using Expr.rec
      (motive_2 := fun parts => ∀ source ∈ parts, SourceAdmissible limit source →
        SourceAdmissible limit (abstractExpr code lookup source)) with
  | empty span | literal _ span | charSet _ span | anchorStart span | anchorEnd span =>
    intro checked
    rw [abstractExpr_shape]
    split
    next _ _ => simp [SourceAdmissible, RustNfaCompile.plan]
    next _ => exact checked
  | concat parts span ih =>
    intro checked
    rw [abstractExpr_shape]
    split
    next _ _ => simp [SourceAdmissible, RustNfaCompile.plan]
    next _ =>
      cases parts with
      | nil => exact checked
      | cons first rest =>
        have accepted : (RustNfaCompile.plans limit (first :: rest)).admitted = true := by
          simpa only [SourceAdmissible, RustNfaCompile.plan] using checked
        have required := (plans_admitted limit _).mp accepted
        have mapped : (RustNfaCompile.plans limit ((first :: rest).map (abstractExpr code lookup))).admitted = true := by
          apply (plans_admitted limit _).mpr
          intro candidate selected
          obtain ⟨previous, inside, rfl⟩ := List.mem_map.mp selected
          exact ih previous inside (required previous inside)
        simpa only [descend, List.map_cons, SourceAdmissible, RustNfaCompile.plan] using mapped
  | alt branches span ih =>
    intro checked
    rw [abstractExpr_shape]
    split
    next _ _ => simp [SourceAdmissible, RustNfaCompile.plan]
    next _ =>
      have accepted : (RustNfaCompile.plans limit branches).admitted = true := by
        simpa only [SourceAdmissible, RustNfaCompile.plan] using checked
      have required := (plans_admitted limit _).mp accepted
      have mapped : (RustNfaCompile.plans limit (branches.map (abstractExpr code lookup))).admitted = true := by
        apply (plans_admitted limit _).mpr
        intro candidate selected
        obtain ⟨previous, inside, rfl⟩ := List.mem_map.mp selected
        exact ih previous inside (required previous inside)
      simpa only [descend, SourceAdmissible, RustNfaCompile.plan] using mapped
  | «repeat» body lo hi span ih =>
    intro checked
    rw [abstractExpr_shape]
    split
    next _ _ => simp [SourceAdmissible, RustNfaCompile.plan]
    next _ =>
      cases hi <;>
        simp only [descend, SourceAdmissible, RustNfaCompile.plan, Bool.and_eq_true] at checked ⊢ <;>
        exact ⟨ih checked.1, checked.2⟩
  | nil =>
    rename_i source member _
    exact (List.not_mem_nil member).elim
  | cons first rest head tail =>
    rename_i source member checked
    rcases List.mem_cons.mp member with rfl | later
    · exact head checked
    · exact tail source later checked

namespace Controls

def outerSpan : Span := ⟨0, 5⟩
def innerSpan : Span := ⟨1, 2⟩
def letter : Scalar := ⟨97, by decide⟩
def inner : Expr := .literal letter innerSpan
def outer : Expr := .repeat inner 1 (some 2) outerSpan
def markerA : Scalar := ⟨0x1F642, by decide⟩
def markerB : Scalar := ⟨0x1F643, by decide⟩
def code (marker : Fin 2) : Scalar := if marker = 0 then markerA else markerB
def targets (marker : Fin 2) : Expr := if marker = 0 then outer else inner

private theorem different_key : RustSourceKey.key outer ≠ RustSourceKey.key inner := by
  simp [RustSourceKey.key, RustSourceKey.zeroSpans, outer, inner]

theorem root_hit_suppresses_nested_lookup :
    materialize code targets {0, 1} [1, 0] outer = .literal markerA outerSpan := by
  have skip : RustSourceKey.sameKey outer (targets 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    exact different_key ((RustSourceKey.sameKey_iff ..).mp same)
  have hit := RustSourceKey.lookup_cons_hit targets ({0, 1} : Finset (Fin 2)) [] outer 0 (by decide) rfl
  have root : RustSourceKey.lookup targets {0, 1} [1, 0] outer = some 0 := by
    unfold RustSourceKey.lookup at hit ⊢
    simpa only [List.find?_cons, skip, Bool.and_false, Bool.cond_false] using hit
  rw [materialize, abstractExpr_shape, root]
  rfl

theorem inactive_root_preserves_repeat_and_replaces_child :
    materialize code targets {1} [0, 1] outer =
      .repeat (.literal markerB innerSpan) 1 (some 2) outerSpan := by
  have root : RustSourceKey.lookup targets {1} [0, 1] outer = none := by
    rw [RustSourceKey.lookup_cons_inactive _ _ _ _ 0 (by decide), RustSourceKey.lookup_singleton]
    exact ite_eq_right (fun h => different_key h.2)
  have child : RustSourceKey.lookup targets {1} [0, 1] inner = some 1 := by
    rw [RustSourceKey.lookup_cons_inactive _ _ _ _ 0 (by decide)]
    exact RustSourceKey.lookup_cons_hit targets {1} [] inner 1 (by decide) rfl
  unfold materialize
  calc
    abstractExpr code (RustSourceKey.lookup targets {1} [0, 1]) outer =
        .repeat (abstractExpr code (RustSourceKey.lookup targets {1} [0, 1]) inner) 1 (some 2) outerSpan := by
      rw [abstractExpr_shape, root]
      rfl
    _ = _ := by
      rw [abstractExpr_shape, child]
      rfl

private theorem empty_lookup (source : Expr) :
    RustSourceKey.lookup targets ∅ [0, 1] source = none :=
  (RustSourceKey.lookup_none_iff ..).mpr (by simp)

theorem no_active_match_keeps_source :
    materialize code targets ∅ [0, 1] outer = outer := by
  unfold materialize
  calc
    abstractExpr code (RustSourceKey.lookup targets ∅ [0, 1]) outer =
        .repeat (abstractExpr code (RustSourceKey.lookup targets ∅ [0, 1]) inner) 1 (some 2) outerSpan := by
      rw [abstractExpr_shape, empty_lookup]
      rfl
    _ = _ := by rw [abstractExpr_shape, empty_lookup]; rfl

theorem duplicate_keys_choose_first_active_position :
    materialize code (fun _ => inner) {0, 1} [1, 0] inner = .literal markerB innerSpan ∧
      materialize code (fun _ => inner) {0, 1} [0, 1] inner = .literal markerA innerSpan := by
  constructor
  · rw [materialize, abstractExpr_shape, RustSourceKey.lookup_cons_hit _ _ _ _ _ (by decide) rfl]
    rfl
  · rw [materialize, abstractExpr_shape, RustSourceKey.lookup_cons_hit _ _ _ _ _ (by decide) rfl]
    rfl

end Controls

end RegexRel.RustScalarAbstraction
