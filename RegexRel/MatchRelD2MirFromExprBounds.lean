module

public import RegexRel.MatchRelD2MirFromExprRoutes
public import RegexRel.MatchRelB4Coherence

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr Span)
open RustNfaCompile (plan plans SourceAdmissible)
open RustParserAnchors (eraseAnchors)
open RustOrientation.SourceReversal (reverseExpr reverseChildren)
open RustSourceCandidates (subexprs mem_subexprs_concat mem_subexprs_alt mem_subexprs_repeat)
open MatchOrient (Mode orient)
open MatchConfig (Job Checked request)
open RustParserRecursive (Parsed)

theorem plans_admitted_iff (limit : Nat) (parts : List Expr) :
    (plans limit parts).admitted = true ↔ ∀ child ∈ parts, SourceAdmissible limit child := by
  induction parts with
  | nil => simp [plans]
  | cons child rest ih =>
    simp [plans, Bool.and_eq_true, ih, SourceAdmissible]

theorem reverseChildren_map (parts : List Expr) : reverseChildren parts = parts.map reverseExpr := by
  induction parts with
  | nil => rfl
  | cons child rest ih => simp [reverseChildren, ih]

/-- Reversal changes concat order and exchanges anchors. The plan's
    admission tests depend only on child admission and numeric operands. -/
theorem reversed_admission (limit : Nat) (expression : Expr) :
    SourceAdmissible limit (reverseExpr expression) ↔ SourceAdmissible limit expression := by
  induction expression using Expr.rec
      (motive_2 := fun parts => ∀ child ∈ parts,
        SourceAdmissible limit (reverseExpr child) ↔ SourceAdmissible limit child) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simp [SourceAdmissible, reverseExpr, plan]
  | concat parts span ih =>
    cases parts with
    | nil => simp [SourceAdmissible, reverseExpr, reverseChildren, plan]
    | cons head rest =>
      rw [reverseExpr, reverseChildren_map]
      cases ordered : ((head :: rest).map reverseExpr).reverse with
      | nil =>
        have len := congrArg List.length ordered
        simp at len
      | cons first later =>
        have planned (h : Expr) (t : List Expr) :
            SourceAdmissible limit (.concat (h :: t) span) ↔
              ∀ child ∈ h :: t, SourceAdmissible limit child := by
          simpa only [SourceAdmissible, plan] using plans_admitted_iff limit (h :: t)
        rw [planned first later, planned head rest, ← ordered]
        simp only [List.mem_reverse, List.forall_mem_map]
        exact ⟨fun got child member => (ih child member).mp (got child member),
          fun got child member => (ih child member).mpr (got child member)⟩
  | alt parts span ih =>
    simp only [SourceAdmissible, reverseExpr, plan]
    simp only [reverseChildren_map, plans_admitted_iff, List.forall_mem_map]
    exact ⟨fun got child member => (ih child member).mp (got child member),
      fun got child member => (ih child member).mpr (got child member)⟩
  | «repeat» body lower upper span ih =>
    cases upper <;> simpa only [SourceAdmissible, reverseExpr, plan, Bool.and_eq_true] using
      and_congr_left (fun _ => ih)
  | nil =>
    rename_i member
    cases member
  | cons head rest ihHead ihRest =>
    rename_i child member
    rcases List.mem_cons.mp member with rfl | later
    · exact ihHead
    · exact ihRest child later

theorem erased_oriented_admission (limit : Nat) (expression : Expr) (mode : Mode) :
    SourceAdmissible limit (orient mode (eraseAnchors expression)) ↔ SourceAdmissible limit expression := by
  unfold orient
  split
  · rw [reversed_admission]
    simp [SourceAdmissible, MatchArena.plan_erased]
  · simp [SourceAdmissible, MatchArena.plan_erased]

theorem admitted_subexpr (limit : Nat) (root member : Expr)
    (admitted : SourceAdmissible limit root) (inside : member ∈ subexprs root) :
    SourceAdmissible limit member := by
  revert admitted inside
  induction root using Expr.rec
      (motive_2 := fun parts => ∀ child ∈ parts,
        SourceAdmissible limit child → member ∈ subexprs child → SourceAdmissible limit member) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    intro admitted inside
    simp only [subexprs, List.mem_singleton] at inside
    exact inside ▸ admitted
  | concat parts span ih =>
    intro admitted inside
    rcases (mem_subexprs_concat ..).mp inside with same | ⟨child, belongs, nested⟩
    · exact same ▸ admitted
    cases parts with
    | nil => cases belongs
    | cons head rest =>
      have all : (plans limit (head :: rest)).admitted = true := by
        simpa only [SourceAdmissible, plan] using admitted
      exact ih child belongs ((plans_admitted_iff ..).mp all child belongs) nested
  | alt parts span ih =>
    intro admitted inside
    rcases (mem_subexprs_alt ..).mp inside with same | ⟨child, belongs, nested⟩
    · exact same ▸ admitted
    have all : (plans limit parts).admitted = true := by simpa only [SourceAdmissible, plan] using admitted
    exact ih child belongs ((plans_admitted_iff ..).mp all child belongs) nested
  | «repeat» body lower upper span ih =>
    intro admitted inside
    rcases (mem_subexprs_repeat ..).mp inside with same | nested
    · exact same ▸ admitted
    apply ih _ nested
    cases upper <;> simp only [SourceAdmissible, plan, Bool.and_eq_true] at admitted
    all_goals exact admitted.1
  | nil =>
    rename_i absent _ _
    cases absent
  | cons head rest ihHead ihRest =>
    rename_i child member valid nested
    rcases List.mem_cons.mp member with rfl | later
    · exact ihHead valid nested
    · exact ihRest child later valid nested

theorem repeat_occurrence_bounds (limit : Nat) (root body : Expr) (lower : Nat)
    (upper : Option Nat) (span : Span) (admitted : SourceAdmissible limit root)
    (occurs : Expr.repeat body lower upper span ∈ subexprs root) :
    lower ≤ limit ∧ ∀ high, upper = some high → lower ≤ high ∧ high ≤ limit := by
  have bounded := admitted_subexpr limit root (.repeat body lower upper span) admitted occurs
  cases upper with
  | none =>
    simp only [SourceAdmissible, plan, Bool.and_eq_true, decide_eq_true_eq] at bounded
    exact ⟨bounded.2, by simp⟩
  | some high =>
    simp only [SourceAdmissible, plan, Bool.and_eq_true, decide_eq_true_eq] at bounded
    obtain ⟨ordered, fits⟩ := bounded.2
    exact ⟨ordered.trans fits, by intro value same; cases same; exact ⟨ordered, fits⟩⟩

/-- The allocator callback need only accept reservations up to the
    configured repetition cap plus one, saturated at the machine word
    limit. Nested bodies count even under an enclosing zero repetition. -/
theorem reservations_of_admission (limit wordMax : Nat) (reserve : Nat → Bool)
    (capacity : ∀ count, count ≤ min wordMax (limit + 1) → reserve count = true)
    (expression : Expr) (admitted : SourceAdmissible limit expression) :
    Reserved reserve wordMax expression := by
  revert admitted
  induction expression using Expr.rec
      (motive_2 := fun parts => (plans limit parts).admitted = true → ReservedList reserve wordMax parts) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => simp [Reserved]
  | concat parts span ih =>
    intro admitted
    cases parts with
    | nil => simp [Reserved, ReservedList]
    | cons head rest =>
      rw [Reserved]
      exact ih (by simpa only [SourceAdmissible, plan] using admitted)
  | alt parts span ih =>
    intro admitted
    rw [Reserved]
    exact ih (by simpa only [SourceAdmissible, plan] using admitted)
  | «repeat» body lower upper span ih =>
    intro admitted
    have bounded := (repeat_occurrence_bounds limit _ body lower upper span admitted
      (RustSourceCandidates.root_mem_subexprs _)).1
    have inside : SourceAdmissible limit body :=
      admitted_subexpr limit (.repeat body lower upper span) body admitted
        ((mem_subexprs_repeat ..).mpr (.inr (RustSourceCandidates.root_mem_subexprs _)))
    rw [Reserved]
    exact ⟨capacity _ (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      (Nat.min_le_right _ _).trans (Nat.succ_le_succ bounded)⟩), ih inside⟩
  | nil => simp [ReservedList]
  | cons head rest ihHead ihRest =>
    rename_i admitted
    simp only [plans, Bool.and_eq_true] at admitted
    rw [ReservedList]
    exact ⟨ihHead admitted.1, ihRest admitted.2⟩

/-- Typed configuration validation supplies positivity of the effective
    repetition policy. The parser's admitted tree therefore meets its
    own repeat limit, even before the larger machine-word bound. -/
theorem configured_oriented_admission {job : Job} {config : Checked} {tree : Parsed}
    (parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree) (mode : Mode) :
    SourceAdmissible (request job config).policy.maxRepeat (orient mode (eraseAnchors tree.expr)) := by
  let policy := (request job config).policy
  have positive : 1 ≤ policy.maxRepeat := config.property.2.2.1
  have direct := RustParserSound.whole_admitted policy job.pattern policy.maxRepeat positive le_rfl tree
    ((ParserSites.parse_ok ..).mp parsed)
  exact (erased_oriented_admission policy.maxRepeat tree.expr mode).mpr direct

end RegexRel.MatchRelD2MirFromExpr
