module

public import RegexRel.MatchRelB2MirEndpoint

@[expose] public section
namespace RegexRel.MatchRelB2MirSyntaxBudget

open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed Sequence atom concatenating alternatives alternating
  leafNode concatNode altNode nextChar stopsConcat)
open RegexSourceLanguage (Policy)

structure Size where
  nodes : Nat
  repeatDepth : Nat

mutual
  def treeSize : Expr → Size
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => ⟨1, 0⟩
    | .concat parts _ | .alt parts _ =>
      let children := forestSize parts
      ⟨children.nodes + 1, children.repeatDepth⟩
    | .repeat body _ _ _ =>
      let child := treeSize body
      ⟨child.nodes + 1, child.repeatDepth + 1⟩
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  def forestSize : List Expr → Size
    | [] => ⟨0, 0⟩
    | first :: tail =>
      let head := treeSize first
      let rest := forestSize tail
      ⟨head.nodes + rest.nodes, max head.repeatDepth rest.repeatDepth⟩
  termination_by forest => sizeOf forest
  decreasing_by
    all_goals simp_wf
    omega
end

theorem with_span (e : Expr) (s : Span) : treeSize (e.withSpan s) = treeSize e := by
  cases e <;> simp [Expr.withSpan, treeSize]

private theorem leaf_size (p : Policy) (input : String) (cursor : Nat) (c : Char) (out : Parsed)
    (h : leafNode p input cursor c = .ok out) : treeSize out.expr = ⟨1, 0⟩ := by
  unfold leafNode at h
  split at h
  · unfold RustParserRecursive.classNode at h
    split at h
    · contradiction
    · obtain rfl := (Except.ok.inj h).symm; simp [treeSize]
  · obtain rfl := (Except.ok.inj h).symm; simp [RustParserRecursive.dotNode, treeSize]
  · unfold RustParserRecursive.escapeNode at h
    split at h
    · contradiction
    · obtain rfl := (Except.ok.inj h).symm; simp [treeSize]
    · obtain rfl := (Except.ok.inj h).symm; simp [treeSize]
  all_goals
    first
    | contradiction
    | (obtain rfl := (Except.ok.inj h).symm; simp [treeSize])
    | (split at h <;> first | contradiction | (obtain rfl := (Except.ok.inj h).symm; simp [treeSize]))

private theorem concat_size (input : String) (start stop : Nat) (parts : List Expr) :
    (treeSize (concatNode input start stop parts)).nodes ≤ (forestSize parts).nodes + 1 ∧
    (treeSize (concatNode input start stop parts)).repeatDepth = (forestSize parts).repeatDepth := by
  cases parts with
  | nil => simp [concatNode, treeSize, forestSize]
  | cons first rest =>
    cases rest <;> simp [concatNode, treeSize, forestSize]

private theorem alt_size (input : String) (start stop : Nat) (first : Expr) (later : List Expr) :
    (treeSize (altNode input start stop first later)).nodes ≤ (treeSize first).nodes + (forestSize later).nodes + 1 ∧
    (treeSize (altNode input start stop first later)).repeatDepth =
      max (treeSize first).repeatDepth (forestSize later).repeatDepth := by
  cases later <;> simp [altNode, treeSize, forestSize]

def AtomBudget (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, atom p input fuel cursor = .ok out →
    (treeSize out.expr).nodes ≤ out.next - cursor ∧
    3 * (treeSize out.expr).repeatDepth + 1 ≤ out.next - cursor

def ConcatBudget (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, cursor ≤ input.toList.length → concatenating p input fuel cursor = .ok out →
    (forestSize out.expressions).nodes ≤ out.next - cursor ∧
    3 * (forestSize out.expressions).repeatDepth ≤ out.next - cursor + 1

def TailBudget (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, cursor ≤ input.toList.length → stopsConcat input cursor = true →
    alternatives p input fuel cursor = .ok out →
    (forestSize out.expressions).nodes ≤ out.next - cursor ∧
    3 * (forestSize out.expressions).repeatDepth ≤ out.next - cursor + 1

def AltBudget (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ cursor out, cursor ≤ input.toList.length → alternating p input fuel cursor = .ok out →
    (treeSize out.expr).nodes ≤ out.next - cursor + 2 ∧
    3 * (treeSize out.expr).repeatDepth ≤ out.next - cursor + 1

private theorem observed_cursor (input : String) {cursor : Nat} {ch : Char}
    (read : nextChar input cursor = some ch) : cursor < input.toList.length := by
  obtain ⟨entry, observed, _⟩ := Option.map_eq_some_iff.mp read
  exact (RustParserStream.bump_success input cursor entry observed).2.1

private theorem piece_budget (p : Policy) (input : String) (start : Nat) (first : Parsed)
    (body : Expr) (next : Nat) (advance : start < first.next) (within : first.next ≤ input.toList.length)
    (initial : (treeSize first.expr).nodes ≤ first.next - start ∧
      3 * (treeSize first.expr).repeatDepth + 1 ≤ first.next - start)
    (repeatRead : RustParserRepeat.parseRepeat p input first.expr first.next = .ok (body, next)) :
    start ≤ next ∧ next ≤ input.toList.length ∧
    (treeSize body).nodes ≤ next - start ∧ 3 * (treeSize body).repeatDepth ≤ next - start + 1 := by
  rcases RustParserRepeat.parse_repeat_contract p input first.expr first.next body next repeatRead with
    ⟨_, rfl, rfl⟩ | ⟨bounds, quant, _, rfl, rfl, _, _, _⟩
  · exact ⟨advance.le, within, initial.1, by have h := initial.2; omega⟩
  · obtain ⟨more, safe⟩ := RustParserRepeat.quantifier_progress p input first.next bounds quant
    simp only [RustParserRepeat.repeated, treeSize]
    exact ⟨advance.le.trans more.le, safe, by have h := initial.1; omega,
      by have h := initial.2; omega⟩

/-- Each concat piece must consume input. A later alternative pays for its
    extra root or empty node with its opening bar. A group spends both
    delimiter characters before its enclosed repeat can receive an outer
    postfix. These charges bound all four mutually recursive parser phases. -/
theorem phase_budget (p : Policy) (input : String) (fuel : Nat) :
    AtomBudget p input fuel ∧ ConcatBudget p input fuel ∧ TailBudget p input fuel ∧ AltBudget p input fuel := by
  induction fuel with
  | zero =>
    simp [AtomBudget, ConcatBudget, TailBudget, AltBudget, atom, concatenating, alternatives, alternating]
  | succ fuel ih =>
    obtain ⟨atomBudget, concatBudget, tailBudget, altBudget⟩ := ih
    obtain ⟨atomProgress, concatProgress, tailProgress, altProgress⟩ :=
      RustParserRecursive.phases_progress p input fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cursor out ran
      rw [atom] at ran
      split at ran
      · contradiction
      next found =>
        have room := observed_cursor input found
        split at ran
        · contradiction
        · cases grouped : alternating p input fuel (cursor + 1) with
          | error reason => simp [grouped, bind, Except.bind] at ran
          | ok inner =>
            simp only [grouped, bind, Except.bind] at ran
            split at ran
            next close =>
              simp only [pure, Except.pure, Except.ok.injEq] at ran
              subst out
              have enter := altProgress (cursor + 1) inner room grouped
              have sizes := altBudget (cursor + 1) inner room grouped
              simp only [with_span]
              obtain ⟨nodes, depth⟩ := sizes
              exact ⟨by omega, by omega⟩
            · contradiction
      next ch _ observed =>
        rw [leaf_size p input cursor ch out ran]
        dsimp only
        have more := (RustParserRecursive.leaf_consumes p input cursor ch out observed ran).1
        exact ⟨by omega, by omega⟩
    · intro cursor out room ran
      rw [concatenating] at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm; simp [forestSize]
      · cases head : atom p input fuel cursor with
        | error reason => simp [head, bind, Except.bind] at ran
        | ok first =>
          simp only [head, bind, Except.bind] at ran
          have progress := atomProgress cursor first head
          cases adjust : RustParserRepeat.parseRepeat p input first.expr first.next with
          | error reason => simp [adjust] at ran
          | ok pair =>
            obtain ⟨body, next⟩ := pair
            simp only [adjust] at ran
            obtain ⟨startOk, endOk, headNodes, headDepth⟩ :=
              piece_budget p input cursor first body next progress.1 progress.2
                (atomBudget cursor first head) adjust
            cases remaining : concatenating p input fuel next with
            | error reason => simp [remaining] at ran
            | ok later =>
              simp only [remaining, pure, Except.pure, Except.ok.injEq] at ran
              subst out
              have advanced := (concatProgress next later endOk remaining).1
              obtain ⟨tailNodes, tailDepth⟩ := concatBudget next later endOk remaining
              simp only [forestSize]
              exact ⟨by omega, by omega⟩
    · intro cursor out room stop ran
      rw [alternatives] at ran
      split at ran
      next bar =>
        have enter := observed_cursor input bar
        cases branches : concatenating p input fuel (cursor + 1) with
        | error reason => simp [branches, bind, Except.bind] at ran
        | ok first =>
          simp only [branches, bind, Except.bind] at ran
          obtain ⟨startOk, endOk, stopped⟩ := concatProgress (cursor + 1) first enter branches
          obtain ⟨headNodes, headDepth⟩ := concatBudget (cursor + 1) first enter branches
          obtain ⟨joinNodes, joinDepth⟩ := concat_size input (cursor + 1) first.next first.expressions
          cases finishing : alternatives p input fuel first.next with
          | error reason => simp [finishing] at ran
          | ok later =>
            simp only [finishing, pure, Except.pure, Except.ok.injEq] at ran
            subst out
            have advanced := (tailProgress first.next later endOk stopped finishing).1
            obtain ⟨tailNodes, tailDepth⟩ := tailBudget first.next later endOk stopped finishing
            simp only [forestSize]
            exact ⟨by omega, by omega⟩
      · obtain rfl := (Except.ok.inj ran).symm; simp [forestSize]
    · intro cursor out room ran
      rw [alternating] at ran
      cases branch : concatenating p input fuel cursor with
      | error reason => simp [branch, bind, Except.bind] at ran
      | ok first =>
        simp only [branch, bind, Except.bind] at ran
        obtain ⟨startOk, endOk, stopped⟩ := concatProgress cursor first room branch
        obtain ⟨headNodes, headDepth⟩ := concatBudget cursor first room branch
        obtain ⟨joinNodes, joinDepth⟩ := concat_size input cursor first.next first.expressions
        cases finishing : alternatives p input fuel first.next with
        | error reason => simp [finishing] at ran
        | ok later =>
          simp only [finishing, pure, Except.pure, Except.ok.injEq] at ran
          subst out
          have advanced := (tailProgress first.next later endOk stopped finishing).1
          obtain ⟨tailNodes, tailDepth⟩ := tailBudget first.next later endOk stopped finishing
          obtain ⟨nodes, depth⟩ := alt_size input cursor later.next
            (concatNode input cursor first.next first.expressions) later.expressions
          dsimp only
          exact ⟨by omega, by omega⟩

theorem whole_budget (p : Policy) (input : String) (out : Parsed)
    (parsed : RustParserRecursive.wholeRun p input = .ok out) :
    (treeSize out.expr).nodes ≤ input.toList.length + 2 ∧
    3 * (treeSize out.expr).repeatDepth ≤ input.toList.length + 1 := by
  have endAt := (RustParserRecursive.parse_recursive_correct p input out parsed).1
  unfold RustParserRecursive.wholeRun at parsed
  cases result : alternating p input (6 * (input.toList.length + 1)) 0 with
  | error reason => simp [result, bind, Except.bind] at parsed
  | ok first =>
    simp only [result, bind, Except.bind] at parsed
    split at parsed
    · simp only [pure, Except.pure, Except.ok.injEq] at parsed
      subst first
      have bounds := (phase_budget p input (6 * (input.toList.length + 1))).2.2.2
        0 out (Nat.zero_le _) result
      simpa only [endAt, Nat.sub_zero] using bounds
    · contradiction

theorem parsed_budget (p : Policy) (input : String) (out : Parsed)
    (parsed : RustParserAnchors.checkedWhole p input = .ok out) :
    (treeSize out.expr).nodes ≤ input.toList.length + 2 ∧
    3 * (treeSize out.expr).repeatDepth ≤ input.toList.length + 1 := by
  unfold RustParserAnchors.checkedWhole at parsed
  cases result : RustParserRecursive.wholeRun p input with
  | error reason => simp [result, bind, Except.bind] at parsed
  | ok first =>
    simp only [result, bind, Except.bind] at parsed
    split at parsed
    · cases (Except.ok.inj parsed)
      exact whole_budget p input out result
    · contradiction

theorem endpoint_budget (p : Policy) (input : String) (out : Parsed)
    (address : MatchRelB2MirEndpoint.Address)
    (parsed : MatchRelB2MirEndpoint.inner p input address = .ok out) :
    (treeSize out.expr).nodes ≤ input.toList.length + 2 ∧
    (treeSize out.expr).repeatDepth ≤ (input.toList.length + 1) / 3 := by
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
    MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
    MatchRelB2MirParseRefine.captured_inner] at parsed
  obtain ⟨nodes, depth⟩ := parsed_budget p input out ((ParserSites.parse_ok ..).mp parsed)
  exact ⟨nodes, by omega⟩


end RegexRel.MatchRelB2MirSyntaxBudget
