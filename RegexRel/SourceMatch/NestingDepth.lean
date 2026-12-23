module

public import RegexRel.SourceMatch.NestingGrammar

@[expose] public section

namespace RegexRel.SourceMatch.Nesting

open RegexSourceLanguage (Policy Form interpret interpretList)

/-- These are the grammar calls that remain live below a group's opener. -/
inductive GrammarFrame where
  | alt | concat | repeat | atom

/-- Each recursive descent retains the four source grammar frames. The current
level can have all four frames live when it reaches a literal. -/
def grammarStack : Nat → List GrammarFrame
  | 0 => [.alt, .concat, .repeat, .atom]
  | pending + 1 => .alt :: .concat :: .repeat :: .atom :: grammarStack pending

theorem grammar_stack_length (pending : Nat) :
    (grammarStack pending).length = 4 * (pending + 1) := by
  induction pending with
  | zero => rfl
  | succ n ih => simp only [grammarStack, List.length_cons, ih]; omega

theorem prefix_depth_le (pre rest : List Char) :
    (walk initial pre).depth ≤ deepest (String.ofList (pre ++ rest)) := by
  have h := walk_depth_le_top initial pre (by decide)
  rw [deepest_eq, String.toList_ofList, walk_append]
  exact Nat.le_trans h (walk_top (walk initial pre) rest)

theorem recursion_bound {text : String} (passed : deepest text ≤ 128)
    (pre rest : List Char) (source : pre ++ rest = text.toList) :
    (grammarStack (walk initial pre).depth).length ≤ 4 * 129 := by
  have h := prefix_depth_le pre rest
  rw [source, String.ofList_toList] at h
  rw [grammar_stack_length]
  omega

def nestedLiteral : Nat → Form
  | 0 => .raw 'a'
  | n + 1 => .group (nestedLiteral n)

theorem nested_depth (n : Nat) : (nestedLiteral n).groupDepth = n := by
  induction n with
  | zero => simp [nestedLiteral, Form.groupDepth]
  | succ n ih => rw [nestedLiteral, Form.groupDepth, ih]

def witnessPolicy : Policy := ⟨.unicode, false, 10, 2^64 - 1⟩

theorem nested_literal_interprets (n : Nat) :
    ∃ r, interpret witnessPolicy (nestedLiteral n) = .ok r := by
  induction n with
  | zero =>
    refine ⟨.atom (literal 'a'.toNat), ?_⟩
    rw [nestedLiteral, interpret]
    rfl
  | succ n ih => simpa only [nestedLiteral, interpret] using ih

/-- A maximal admitted group chain has a literal at its deepest point.
The numerical limit used by count_states is below its grammar frame count. -/
theorem grammar_frames_counterexample :
    ∃ f r, interpret witnessPolicy f = .ok r ∧
      scan (String.ofList f.spelling) = .ok () ∧
      3 * 129 + 1 < (grammarStack f.groupDepth).length := by
  let f := nestedLiteral 128
  obtain ⟨r, parsed⟩ := nested_literal_interprets 128
  refine ⟨f, r, parsed, ?_, ?_⟩
  · rw [scan_iff, deepest_form parsed, nested_depth]
  · change 3 * 129 + 1 < (grammarStack (nestedLiteral 128).groupDepth).length
    rw [grammar_stack_length, nested_depth]
    decide

mutual
  def interpretedDepth : PublicAst CharClass → Nat
    | .empty | .atom _ => 1
    | .repeat body _ _ => interpretedDepth body + 1
    | .concat parts | .alt parts => interpretedDepths parts + 1
  termination_by ast => sizeOf ast
  decreasing_by all_goals simp_wf; all_goals omega

  def interpretedDepths : List (PublicAst CharClass) → Nat
    | [] => 0
    | ast :: rest => max (interpretedDepth ast) (interpretedDepths rest)
  termination_by asts => sizeOf asts
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- A grammar phase permits one wrapper for each constructor still reachable
before consuming another opener. Grouping itself only changes the span. -/
private def allowance : Form → Nat
  | .repeat .. => 2
  | .concat .. => 3
  | .alt .. => 4
  | _ => 1

private theorem depth_list {policy : Policy} {parts : List Form} {asts : List (PublicAst CharClass)}
    (interpreted : interpretList policy parts = .ok asts) (stage : Nat)
    (children : ∀ f ∈ parts, ∀ a, interpret policy f = .ok a →
      interpretedDepth a ≤ 3 * f.groupDepth + stage) :
    interpretedDepths asts ≤ 3 * Form.groupDepths parts + stage := by
  induction parts generalizing asts with
  | nil =>
    simp only [interpretList, pure, Except.pure, Except.ok.injEq] at interpreted
    subst asts
    simp [interpretedDepths, Form.groupDepths]
  | cons first rest ih =>
    simp only [interpretList, bind, Except.bind] at interpreted
    split at interpreted <;> try contradiction
    rename_i head headOK
    split at interpreted <;> try contradiction
    rename_i tail tailOK
    obtain rfl := (Except.ok.inj interpreted).symm
    have h := children first List.mem_cons_self head headOK
    have ts := ih tailOK (fun f mem => children f (List.mem_cons_of_mem _ mem))
    rw [interpretedDepths, Form.groupDepths]
    omega

private theorem depth_form (policy : Policy) (form : Form) {ast : PublicAst CharClass}
    (h : interpret policy form = .ok ast) :
    interpretedDepth ast ≤ 3 * form.groupDepth + allowance form := by
  cases eq : form with
  | raw ch =>
    simp only [eq, interpret] at h
    split at h <;> try contradiction
    simp only [RegexSourceLanguage.resolveEscape] at h
    split at h <;> simp_all [Except.map, Form.groupDepth, allowance]
    subst ast
    simp [interpretedDepth]
  | escaped ch =>
    simp only [eq, interpret, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i item accepted
    cases result : RegexSourceLanguage.resolveEscape policy item <;>
      simp_all [Except.map, Form.groupDepth, allowance]
    subst ast
    simp [interpretedDepth]
  | dot | startAnchor | endAnchor =>
    simp_all [interpret, Form.groupDepth, allowance]
    all_goals subst ast; simp [interpretedDepth]
  | bracket negated items =>
    simp only [eq, interpret] at h
    cases hclass : RegexSourceLanguage.bracket policy negated items <;>
      simp_all [Except.map, Form.groupDepth, allowance]
    subst ast
    simp [interpretedDepth]
  | group body =>
    simp only [eq, interpret] at h
    have inner := depth_form policy body h
    have stage : allowance body ≤ 4 := by cases body <;> simp [allowance]
    simp only [Form.groupDepth, allowance]
    omega
  | «repeat» body q =>
    simp only [eq, interpret, bind, Except.bind, throw, throwThe] at h
    split at h <;> try contradiction
    rename_i isAtom
    split at h <;> try contradiction
    rename_i inner bodyOK
    split at h <;> try contradiction
    rename_i bounds quantifierOK
    obtain rfl := (Except.ok.inj h).symm
    have hbody := depth_form policy body bodyOK
    have stage : allowance body = 1 := by
      cases body <;> simp_all [Form.atom, allowance]
    simp only [Form.groupDepth, interpretedDepth, allowance]
    omega
  | concat parts =>
    simp only [eq, interpret, bind, Except.bind, throw, throwThe] at h
    split at h <;> try contradiction
    rename_i allowed
    split at h <;> try contradiction
    rename_i converted convertedOK
    obtain rfl := (Except.ok.inj h).symm
    have depth := depth_list convertedOK 2 fun f mem a meaning => by
      have smaller := List.sizeOf_lt_of_mem mem
      have good : f.piece = true := by
        apply List.all_eq_true.mp _ f mem
        cases all : parts.all Form.piece <;> simp_all
      have stage : allowance f ≤ 2 := by cases f <;> simp_all [Form.piece, allowance]
      have inner := depth_form policy f meaning
      omega
    simp only [Form.groupDepth, interpretedDepth, allowance]
    omega
  | alt parts =>
    simp only [eq, interpret, bind, Except.bind, throw, throwThe] at h
    split at h <;> try contradiction
    rename_i allowed
    split at h <;> try contradiction
    rename_i converted convertedOK
    obtain rfl := (Except.ok.inj h).symm
    have depth := depth_list convertedOK 3 fun f mem a meaning => by
      have smaller := List.sizeOf_lt_of_mem mem
      have good : f.branch = true := by
        apply List.all_eq_true.mp _ f mem
        cases all : parts.all Form.branch <;> simp_all
      have stage : allowance f ≤ 3 := by cases f <;> simp_all [Form.branch, allowance]
      have inner := depth_form policy f meaning
      omega
    simp only [Form.groupDepth, interpretedDepth, allowance]
    omega
termination_by sizeOf form
decreasing_by all_goals simp_wf; all_goals simp_all; all_goals omega

/-- For an interpreted source form, the 388 limit accounts for the three
possible wrappers at each group level and the innermost leaf. -/
theorem interpreted_depth_bound {policy : Policy} {form : Form} {ast : PublicAst CharClass}
    (h : interpret policy form = .ok ast)
    (passed : scan (String.ofList form.spelling) = .ok ()) :
    interpretedDepth ast ≤ 3 * 129 + 1 := by
  have height := (scan_iff _).mp passed
  rw [deepest_form h] at height
  have depth := depth_form policy form h
  have stage : allowance form ≤ 4 := by cases form <;> simp [allowance]
  omega

end RegexRel.SourceMatch.Nesting
