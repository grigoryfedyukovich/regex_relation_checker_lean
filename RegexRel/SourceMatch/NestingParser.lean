module

public import RegexRel.SourceMatch.NestingDepth
import all RegexRel.SourceMatch.NestingGrammar
import all RegexRel.RustParserSound

@[expose] public section

namespace RegexRel.SourceMatch.Nesting

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open RustNfaCompile (plan plans)
open RustParserSound (Reads ReadsForm leaf_reads_form quantifier_grammar)
open RustParserRecursive (Parsed Sequence nextChar atom concatenating alternatives alternating concatNode altNode)

/-- A recursive grammar cursor enters outside a class or escape. Its source
prefix has left exactly the enclosing groups open. -/
def AtGroup (input : String) (cursor depth : Nat) : Prop :=
  ∃ top, walk initial (input.toList.take cursor) = ⟨.outside, false, depth, top⟩

private theorem reads_take {input : String} {i j : Nat} {chars : List Char}
    (read : Reads input i chars j) :
    input.toList.take j = input.toList.take i ++ chars := by
  apply (List.append_left_inj (input.toList.drop j)).mp
  rw [List.take_append_drop, List.append_assoc, ← read.2, List.take_append_drop]

private theorem group_fits {input : String} {i depth : Nat} (entry : AtGroup input i depth) :
    depth ≤ deepest input := by
  obtain ⟨top, state⟩ := entry
  have h := prefix_depth_le (input.toList.take i) (input.toList.drop i)
  rw [List.take_append_drop, String.ofList_toList, state] at h
  exact h

private theorem after_char {input : String} {i depth newDepth : Nat} {ch : Char}
    (entry : AtGroup input i depth) (read : nextChar input i = some ch)
    (effect : ∀ top, ∃ newTop, step ⟨.outside, false, depth, top⟩ ch =
      ⟨.outside, false, newDepth, newTop⟩) :
    AtGroup input (i + 1) newDepth := by
  obtain ⟨top, h⟩ := entry
  obtain ⟨newTop, stepOK⟩ := effect top
  refine ⟨newTop, ?_⟩
  rw [reads_take (Reads.character read), walk_append, h]
  exact stepOK

private theorem after_balanced {input : String} {i j depth height : Nat} {chars : List Char}
    (entry : AtGroup input i depth) (read : Reads input i chars j) (balanced : Balanced chars height) :
    AtGroup input j depth := by
  obtain ⟨top, h⟩ := entry
  have invariant := walk_depth_le_top initial (input.toList.take i) (by decide)
  rw [h] at invariant
  refine ⟨max top (depth + height), ?_⟩
  rw [reads_take read, walk_append, h]
  exact balanced depth top invariant

private theorem leaf_depth {p : Policy} {input : String} {start : Nat} {ch : Char} {out : Parsed}
    (accepted : RustParserRecursive.leafNode p input start ch = .ok out) :
    (plan p.wordMax out.expr).depth = 1 := by
  unfold RustParserRecursive.leafNode at accepted
  split at accepted
  · unfold RustParserRecursive.classNode at accepted
    split at accepted <;> try contradiction
    obtain rfl := (Except.ok.inj accepted).symm
    simp [plan]
  · obtain rfl := (Except.ok.inj accepted).symm
    simp [RustParserRecursive.dotNode, plan]
  · unfold RustParserRecursive.escapeNode at accepted
    split at accepted <;> try contradiction
    all_goals obtain rfl := (Except.ok.inj accepted).symm; simp [plan]
  all_goals try contradiction
  all_goals try (obtain rfl := (Except.ok.inj accepted).symm; simp [plan])
  split at accepted
  · obtain rfl := (Except.ok.inj accepted).symm
    simp [plan]
  · contradiction

private theorem with_span_depth (limit : Nat) (expr : Expr) (span : Span) :
    (plan limit (expr.withSpan span)).depth = (plan limit expr).depth := by
  cases expr with
  | concat parts _ => cases parts <;> simp [Expr.withSpan, plan]
  | «repeat» body lo hi _ => cases hi <;> simp [Expr.withSpan, plan]
  | alt parts _ => simp [Expr.withSpan, plan]
  | _ => simp [Expr.withSpan, plan]

private theorem cons_depth (limit : Nat) (first : Expr) (rest : List Expr) :
    (plans limit (first :: rest)).depth = max (plan limit first).depth (plans limit rest).depth := by
  rw [plans]

private theorem concat_depth (p : Policy) (input : String) (i j : Nat) (parts : List Expr) (bound : Nat)
    (h : (plans p.wordMax parts).depth ≤ bound) :
    (plan p.wordMax (concatNode input i j parts)).depth ≤ bound + 1 := by
  cases parts with
  | nil => simp [concatNode, plan]
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [concatNode, plans, Nat.max_zero] at h ⊢
      omega
    | cons second rest =>
      simp only [concatNode, plan]
      omega

private theorem alt_depth (p : Policy) (input : String) (i j : Nat) (first : Expr) (rest : List Expr)
    (bound : Nat) (head : (plan p.wordMax first).depth ≤ bound)
    (tail : (plans p.wordMax rest).depth ≤ bound) :
    (plan p.wordMax (altNode input i j first rest)).depth ≤ bound + 1 := by
  cases rest with
  | nil => simp only [altNode]; omega
  | cons second rest => simp only [altNode, plan, cons_depth] at *; omega

private theorem repeated_depth {p : Policy} {input : String} {body out : Expr} {i j depth : Nat}
    (entry : AtGroup input i depth) (h : RustParserRepeat.parseRepeat p input body i = .ok (out, j)) :
    AtGroup input j depth ∧ (plan p.wordMax out).depth ≤ (plan p.wordMax body).depth + 1 := by
  rcases RustParserRepeat.parse_repeat_contract p input body i out j h with
    ⟨_, rfl, rfl⟩ | ⟨bounds, counted, _, rfl, rfl, _, _, _⟩
  · exact ⟨entry, by omega⟩
  · obtain ⟨q, text, accepted⟩ := quantifier_grammar p input i bounds counted
    refine ⟨after_balanced entry text (balanced_quantifier accepted), ?_⟩
    cases top : bounds.hi <;> simp [RustParserRepeat.repeated, plan, top]

private def AtomDepth (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ i d out, AtGroup input i d → RustParserRecursive.stopsConcat input i = false →
    atom p input fuel i = .ok out →
      AtGroup input out.next d ∧ (plan p.wordMax out.expr).depth ≤ 3 * (deepest input - d) + 1

private def ConcatDepth (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ i d out, AtGroup input i d → concatenating p input fuel i = .ok out →
    AtGroup input out.next d ∧ (plans p.wordMax out.expressions).depth ≤ 3 * (deepest input - d) + 2

private def TailDepth (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ i d out, AtGroup input i d → alternatives p input fuel i = .ok out →
    AtGroup input out.next d ∧ (plans p.wordMax out.expressions).depth ≤ 3 * (deepest input - d) + 3

private def AltDepth (p : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ i d out, AtGroup input i d → alternating p input fuel i = .ok out →
    AtGroup input out.next d ∧ (plan p.wordMax out.expr).depth ≤ 3 * (deepest input - d) + 4

/-- The recursive descent uses one additional open group, whereas another
piece or alternative stays at the same level. Each AST wrapper is charged
once per phase, including when the generated parser model uses list recursion. -/
private theorem phases_depth (p : Policy) (input : String) (fuel : Nat) :
    AtomDepth p input fuel ∧ ConcatDepth p input fuel ∧
      TailDepth p input fuel ∧ AltDepth p input fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i d out pos
    · intro more accepted; simp [atom] at accepted
    · intro accepted; simp [concatenating] at accepted
    · intro accepted; simp [alternatives] at accepted
    · intro accepted; simp [alternating] at accepted
  | succ n ih =>
    obtain ⟨atoms, cats, tails, alts⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i d out pos more accepted
      rw [atom] at accepted
      split at accepted
      · contradiction
      next opening =>
        split at accepted
        · contradiction
        · have entered : AtGroup input (i + 1) (d + 1) :=
            after_char pos opening (fun t => ⟨max t (d + 1), rfl⟩)
          cases nested : alternating p input n (i + 1) with
          | error _ => simp [nested, bind, Except.bind] at accepted
          | ok inner =>
            simp only [nested, bind, Except.bind] at accepted
            split at accepted
            next close =>
              obtain rfl := (Except.ok.inj accepted).symm
              obtain ⟨offset, height⟩ := alts _ _ _ entered nested
              refine ⟨after_char offset close (fun t => ⟨t, rfl⟩), ?_⟩
              simp only [with_span_depth]
              have fit := group_fits entered
              omega
            · contradiction
      next ch notGroup read =>
        have notBar : ch ≠ '|' := by
          intro same
          subst ch
          simp [RustParserRecursive.stopsConcat, read] at more
        obtain ⟨form, _, text, _, interpreted, allowed, _⟩ :=
          leaf_reads_form p input i ch out read notGroup notBar accepted
        exact ⟨after_balanced pos text (balanced_form p form allowed), by rw [leaf_depth accepted]; omega⟩
    · intro i d out pos accepted
      rw [concatenating] at accepted
      split at accepted
      · obtain rfl := (Except.ok.inj accepted).symm
        exact ⟨pos, by simp [plans]⟩
      next notStopped =>
        cases read : atom p input n i with
        | error _ => simp [read, bind, Except.bind] at accepted
        | ok a =>
          simp only [read, bind, Except.bind] at accepted
          cases repetition : RustParserRepeat.parseRepeat p input a.expr a.next with
          | error _ => simp [repetition] at accepted
          | ok piece =>
            obtain ⟨expr, next⟩ := piece
            simp only [repetition] at accepted
            cases later : concatenating p input n next with
            | error _ => simp [later] at accepted
            | ok tail =>
              simp [later, pure, Except.pure] at accepted
              subst out
              have ha := atoms _ _ _ pos (Bool.eq_false_iff.mpr notStopped) read
              have rep := repeated_depth ha.1 repetition
              have ht := cats _ _ _ rep.1 later
              refine ⟨ht.1, ?_⟩
              change (plans p.wordMax (expr :: tail.expressions)).depth ≤ _
              rw [cons_depth]
              omega
    · intro i d out pos accepted
      rw [alternatives] at accepted
      split at accepted
      next bar =>
        have start := after_char pos bar (fun t => ⟨t, rfl⟩)
        cases read : concatenating p input n (i + 1) with
        | error _ => simp [read, bind, Except.bind] at accepted
        | ok branch =>
          simp only [read, bind, Except.bind] at accepted
          have first := cats _ _ _ start read
          cases later : alternatives p input n branch.next with
          | error _ => simp [later] at accepted
          | ok next =>
            simp [later, pure, Except.pure] at accepted
            subst out
            have last := tails _ _ _ first.1 later
            have body := concat_depth p input (i + 1) branch.next branch.expressions _ first.2
            refine ⟨last.1, ?_⟩
            change (plans p.wordMax (concatNode input (i + 1) branch.next branch.expressions :: next.expressions)).depth ≤ _
            rw [cons_depth]
            omega
      · obtain rfl := (Except.ok.inj accepted).symm
        exact ⟨pos, by simp [plans]⟩
    · intro i d out pos accepted
      rw [alternating] at accepted
      cases read : concatenating p input n i with
      | error _ => simp [read, bind, Except.bind] at accepted
      | ok branch =>
        simp only [read, bind, Except.bind] at accepted
        have first := cats _ _ _ pos read
        cases later : alternatives p input n branch.next with
        | error _ => simp [later] at accepted
        | ok next =>
          simp [later, pure, Except.pure] at accepted
          subst out
          have last := tails _ _ _ first.1 later
          have body := concat_depth p input i branch.next branch.expressions _ first.2
          exact ⟨last.1, by apply alt_depth <;> omega⟩

/-- Reachable grammar entries in the recursive descent. A failed operand
does not start another piece or branch. A group may be entered before its
body produces a result. -/
inductive GrammarCall (p : Policy) (input : String) : GrammarFrame → Nat → Nat → Prop where
  | root : GrammarCall p input .alt 0 0
  | concat {i d} (parent : GrammarCall p input .alt i d) :
      GrammarCall p input .concat i d
  | repeat {i d} (parent : GrammarCall p input .concat i d)
      (more : RustParserRecursive.stopsConcat input i = false) :
      GrammarCall p input .repeat i d
  | atom {i d} (parent : GrammarCall p input .repeat i d) :
      GrammarCall p input .atom i d
  | group {i d} (parent : GrammarCall p input .atom i d)
      (opener : nextChar input i = some '(')
      (plain : nextChar input (i + 1) ≠ some '?') :
      GrammarCall p input .alt (i + 1) (d + 1)
  | nextPiece {i j d fuel tree expr} (parent : GrammarCall p input .repeat i d)
      (more : RustParserRecursive.stopsConcat input i = false)
      (body : RustParserRecursive.atom p input fuel i = .ok tree)
      (quantifier : RustParserRepeat.parseRepeat p input tree.expr tree.next = .ok (expr, j))
      (continues : RustParserRecursive.stopsConcat input j = false) :
      GrammarCall p input .repeat j d
  | nextBranch {i d fuel branch} (parent : GrammarCall p input .concat i d)
      (finished : concatenating p input fuel i = .ok branch)
      (bar : nextChar input branch.next = some '|') :
      GrammarCall p input .concat (branch.next + 1) d

def GrammarFrame.levelWidth : GrammarFrame → Nat
  | .alt => 1
  | .concat => 2
  | .repeat => 3
  | .atom => 4

theorem live_groups_exact {p : Policy} {input : String} {phase : GrammarFrame} {i d : Nat}
    (call : GrammarCall p input phase i d) : AtGroup input i d := by
  induction call with
  | root => exact ⟨0, rfl⟩
  | concat _ entry | «repeat» _ _ entry | atom _ entry => exact entry
  | group _ opener _ entry =>
    exact after_char entry opener (fun t => ⟨max t _, rfl⟩)
  | @nextPiece i j d fuel tree expr _ more body quantifier _ entry =>
    have out := (phases_depth p input fuel).1 i d tree entry more body
    exact (repeated_depth out.1 quantifier).1
  | @nextBranch i d fuel branch _ finished bar entry =>
    have out := (phases_depth p input fuel).2.1 i d branch entry finished
    exact after_char out.1 bar (fun t => ⟨t, rfl⟩)

/-- Every reachable grammar entry fits the source call-stack bound. This
includes entries on patterns that eventually fail to parse. -/
theorem grammar_call_depth {p : Policy} {input : String} {phase : GrammarFrame} {i d : Nat}
    (call : GrammarCall p input phase i d) (passed : scan input = .ok ()) :
    4 * d + phase.levelWidth ≤ 4 * 129 := by
  have live := group_fits (live_groups_exact call)
  have checked := (scan_iff input).mp passed
  have width : phase.levelWidth ≤ 4 := by cases phase <;> decide
  omega

private theorem nested_literal_spelling (n : Nat) :
    (nestedLiteral n).spelling = List.replicate n '(' ++ 'a' :: List.replicate n ')' := by
  induction n with
  | zero => simp [nestedLiteral, RegexSourceLanguage.Form.spelling]
  | succ n ih =>
    rw [nestedLiteral, RegexSourceLanguage.Form.spelling, ih]
    rw [List.replicate_succ (a := '('), List.replicate_succ' (a := ')')]
    simp only [List.cons_append, List.append_assoc]

private theorem nested_literal_char {n i : Nat} (h : i ≤ n) :
    nextChar (String.ofList (nestedLiteral n).spelling) i = some (if i < n then '(' else 'a') := by
  rw [RustParserSound.nextChar_drop, String.toList_ofList, nested_literal_spelling,
    List.drop_append_of_le_length (by simpa using h), List.drop_replicate]
  by_cases inside : i < n
  · cases gap : n - i with
    | zero => omega
    | succ k => simp [inside, List.replicate_succ]
  · simp [inside, Nat.sub_eq_zero_of_le (by omega : n ≤ i)]

private theorem nested_literal_calls (n i : Nat) (h : i ≤ n) :
    GrammarCall witnessPolicy (String.ofList (nestedLiteral n).spelling) .alt i i := by
  induction i with
  | zero => exact .root
  | succ i ih =>
    have before : i < n := by omega
    have opener := nested_literal_char (n := n) (i := i) (by omega)
    have plain : nextChar (String.ofList (nestedLiteral n).spelling) (i + 1) ≠ some '?' := by
      rw [nested_literal_char h]
      split <;> decide
    rw [ite_eq_left before] at opener
    have more : RustParserRecursive.stopsConcat (String.ofList (nestedLiteral n).spelling) i = false := by
      simp [RustParserRecursive.stopsConcat, opener]
    exact .group (.atom (.repeat (.concat (ih (by omega))) more)) opener plain

theorem grammar_depth_388_counterexample :
    ∃ input, scan input = .ok () ∧ GrammarCall witnessPolicy input .atom 128 128 ∧
      3 * 129 + 1 < 4 * 128 + GrammarFrame.atom.levelWidth := by
  let input := String.ofList (nestedLiteral 128).spelling
  obtain ⟨ast, accepted⟩ := nested_literal_interprets 128
  refine ⟨input, ?_, ?_, by decide⟩
  · rw [scan_iff, deepest_form accepted, nested_depth]
  · have atRoot := nested_literal_calls 128 128 (by decide)
    have literal : nextChar input 128 = some 'a' := by
      simpa using nested_literal_char (n := 128) (i := 128) (by decide)
    have more : RustParserRecursive.stopsConcat input 128 = false := by
      simp [RustParserRecursive.stopsConcat, literal]
    exact .atom (.repeat (.concat atRoot) more)

theorem parsed_depth_bound (p : Policy) (input : String) (out : Parsed)
    (parsed : RustParserAnchors.checkedWhole p input = .ok out)
    (passed : scan input = .ok ()) :
    (plan p.wordMax out.expr).depth ≤ 3 * 129 + 1 := by
  unfold RustParserAnchors.checkedWhole RustParserRecursive.wholeRun at parsed
  cases read : alternating p input (6 * (input.toList.length + 1)) 0 with
  | error _ => simp [read, bind, Except.bind] at parsed
  | ok tree =>
    by_cases consumed : nextChar input tree.next = none
    · cases anchors : RustParserAnchors.validateAnchors tree.expr with
      | some _ => simp [read, consumed, anchors, bind, pure, throw, Except.bind, Except.pure] at parsed
      | none =>
        simp [read, consumed, anchors, bind, pure, Except.bind, Except.pure] at parsed
        subst out
        have phase := (phases_depth p input (6 * (input.toList.length + 1))).2.2.2 0 0 tree ⟨0, rfl⟩ read
        have scanOK := (scan_iff input).mp passed
        omega
    · simp [read, consumed, bind, throw, Except.bind] at parsed

theorem guarded_ast_depth (cfg : MatchRelG3RawNfa.NativeConfig) (input : String) (out : Parsed)
    (parsed : Guarded.parse cfg input = .ok out) :
    (plan cfg.policy.wordMax out.expr).depth ≤ 3 * 129 + 1 := by
  rw [Guarded.parse_guarded] at parsed
  cases h : scan input with
  | error _ => simp [h] at parsed
  | ok u =>
    cases u
    simp only [h] at parsed
    exact parsed_depth_bound cfg.policy input out
      ((ParserSites.parse_ok _ _ _).mp ((Parse.run_ok _ _ _).mp parsed)) h

end RegexRel.SourceMatch.Nesting
