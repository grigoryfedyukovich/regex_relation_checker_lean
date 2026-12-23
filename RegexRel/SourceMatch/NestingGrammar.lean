module

public import RegexRel.SourceMatch.Nesting

@[expose] public section

namespace RegexRel.RegexSourceLanguage

mutual
  def Form.groupDepth : Form → Nat
    | .group body => body.groupDepth + 1
    | .repeat body _ => body.groupDepth
    | .concat parts | .alt parts => Form.groupDepths parts
    | _ => 0
  termination_by form => sizeOf form
  decreasing_by all_goals simp_wf; all_goals omega

  def Form.groupDepths : List Form → Nat
    | [] => 0
    | part :: parts => max part.groupDepth (Form.groupDepths parts)
  termination_by forms => sizeOf forms
  decreasing_by all_goals simp_wf; all_goals omega
end

end RegexRel.RegexSourceLanguage

namespace RegexRel.SourceMatch.Nesting

open RegexSourceLanguage

/-- Scanning a complete spelling closes every class and group it opens.
The peak it contributes is its relative depth plus the starting depth. -/
def Balanced (chars : List Char) (height : Nat) : Prop :=
  ∀ d t, d ≤ t → walk ⟨.outside, false, d, t⟩ chars =
    ⟨.outside, false, d, max t (d + height)⟩

private theorem balanced_nil : Balanced [] 0 := by
  intro d t ht
  simp [walk, Nat.max_eq_left ht]

private theorem balanced_append {xs ys : List Char} {i j : Nat}
    (x : Balanced xs i) (y : Balanced ys j) : Balanced (xs ++ ys) (max i j) := by
  intro d t ht
  rw [walk_append, x d t ht, y d _ (by omega)]
  congr 1
  omega

private theorem balanced_append_zero {xs ys : List Char} {i : Nat}
    (x : Balanced xs i) (y : Balanced ys 0) : Balanced (xs ++ ys) i := by
  simpa using balanced_append x y

private theorem balanced_scalar (ch : Char)
    (bracket : ch ≠ '[') (left : ch ≠ '(') (right : ch ≠ ')') (slash : ch ≠ '\\') :
    Balanced [ch] 0 := by
  intro d t ht
  rw [walk, List.foldl_cons, List.foldl_nil]
  unfold step
  have clear : (ch == '\\') = false := Bool.eq_false_iff.mpr (fun eq => slash (beq_iff_eq.mp eq))
  simp only [Bool.false_eq_true, ↓reduceIte, clear, Nat.add_zero, Nat.max_eq_left ht]

private theorem balanced_plain (ch : Char) (h : ordinary ch = true) : Balanced [ch] 0 := by
  apply balanced_scalar <;> intro same <;> subst ch <;> contradiction

private theorem balanced_escape (ch : Char) : Balanced ['\\', ch] 0 := by
  intro d t ht
  rw [Nat.add_zero, Nat.max_eq_left ht]
  rfl

private theorem balanced_group {chars : List Char} {height : Nat} (body : Balanced chars height) :
    Balanced ('(' :: chars ++ [')']) (height + 1) := by
  intro d t ht
  have start : d + 1 ≤ max t (d + 1) := Nat.le_max_right _ _
  change walk (step ⟨.outside, false, d, t⟩ '(') (chars ++ [')']) = _
  change walk ⟨.outside, false, d + 1, max t (d + 1)⟩ (chars ++ [')']) = _
  rw [walk_append, body _ _ start]
  have arith : max (max t (d + 1)) (d + 1 + height) = max t (d + (height + 1)) := by omega
  rw [← arith]
  rfl

private theorem decimal_chars {policy : Policy} {digits : List Char} {number : Nat}
    (accepted : decimal policy digits = .ok number) :
    ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9' := by
  unfold decimal at accepted
  split at accepted
  · contradiction
  · rename_i valid
    simp only [Bool.or_eq_true, Bool.not_eq_true, not_or] at valid
    intro c mem
    have validDigits : digits.all (fun ch => '0' ≤ ch && ch ≤ '9') = true := by
      cases h : digits.all (fun ch => '0' ≤ ch && ch ≤ '9') <;> simp_all
    have okay := (List.all_eq_true.mp validDigits) c mem
    simpa using okay

private theorem balanced_digits (digits : List Char) (h : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') :
    Balanced digits 0 := by
  induction digits with
  | nil => exact balanced_nil
  | cons ch rest ih =>
    have bounds := h ch (List.mem_cons_self)
    have head : Balanced [ch] 0 := by
      apply balanced_scalar <;> intro same <;> subst ch <;> exact (by decide : ¬ (_ ∧ _)) bounds
    exact balanced_append_zero head (ih fun c mem => h c (List.mem_cons_of_mem _ mem))

private theorem balanced_quantifier {policy : Policy} {q : Quantifier} {bounds : Nat × Option Nat}
    (accepted : q.bounds policy = .ok bounds) : Balanced q.spelling 0 := by
  have left : Balanced ['{'] 0 := balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  have right : Balanced ['}'] 0 := balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  have comma : Balanced [','] 0 := balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  cases q with
  | star => exact balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  | plus => exact balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  | optional => exact balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  | exact digits | atLeast digits =>
    simp only [Quantifier.bounds, bind, Except.bind] at accepted
    split at accepted <;> try contradiction
    rename_i number counted
    have inner := balanced_digits digits (decimal_chars counted)
    first
      | exact (show Balanced (['{'] ++ (digits ++ ['}'])) 0 from
          balanced_append_zero left (balanced_append_zero inner right))
      | exact (show Balanced (['{'] ++ (digits ++ [',', '}'])) 0 from
          balanced_append_zero left (balanced_append_zero inner (balanced_append_zero comma right)))
  | between low high =>
    simp only [Quantifier.bounds, bind, Except.bind] at accepted
    split at accepted <;> try contradiction
    rename_i ln lower
    split at accepted <;> try contradiction
    rename_i hn upper
    simpa only [Quantifier.spelling, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using
      balanced_append_zero left (balanced_append_zero (balanced_digits low (decimal_chars lower))
      (balanced_append_zero comma (balanced_append_zero (balanced_digits high (decimal_chars upper)) right)))

private def firstItem : ClassPosition → Bool
  | .opened | .negated => true
  | _ => false

private theorem class_token {policy : Policy} {p : ClassPosition} {token : ClassToken} {view : Escape}
    (inside : p ≠ .outside) (caret : p = .opened → token.spelling.head? ≠ some '^')
    (accepted : token.meaning policy (firstItem p) = .ok view) (d t : Nat) :
    walk ⟨p, false, d, t⟩ token.spelling = ⟨.inside, false, d, t⟩ := by
  cases token with
  | escaped code => cases p <;> first | contradiction | rfl
  | raw ch =>
    have notSlash : ch ≠ '\\' := by
      intro same
      subst ch
      simp [ClassToken.meaning] at accepted
    cases p with
    | outside => contradiction
    | opened =>
      have notCaret : ch ≠ '^' := by simpa [ClassToken.spelling] using caret rfl
      simp only [ClassToken.spelling, walk, List.foldl_cons, List.foldl_nil, step,
        Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all
    | negated =>
      change (step ⟨.negated, false, d, t⟩ ch) = _
      simp [step, notSlash]
    | inside =>
      have notClose : ch ≠ ']' := by
        intro same
        subst ch
        simp [ClassToken.meaning, firstItem] at accepted
      simp only [ClassToken.spelling, walk, List.foldl_cons, List.foldl_nil, step,
        Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all

private theorem token_head_append (token : ClassToken) (rest : List Char) :
    (token.spelling ++ rest).head? = token.spelling.head? := by
  cases token <;> rfl

private theorem class_item {policy : Policy} {p : ClassPosition} {item : ClassItem} {set : CharClass}
    (inside : p ≠ .outside) (caret : p = .opened → item.spelling.head? ≠ some '^')
    (accepted : item.meaning policy (firstItem p) = .ok set) (d t : Nat) :
    walk ⟨p, false, d, t⟩ item.spelling = ⟨.inside, false, d, t⟩ := by
  cases item with
  | unit token =>
    simp only [ClassItem.meaning, bind, Except.bind] at accepted
    split at accepted <;> try contradiction
    rename_i view success
    exact class_token inside caret success d t
  | range lower upper =>
    simp only [ClassItem.meaning, bind, Except.bind] at accepted
    split at accepted <;> try contradiction
    rename_i lv low
    split at accepted <;> try contradiction
    rename_i uv high
    simp only [ClassItem.spelling, List.append_assoc, walk_append]
    rw [class_token inside (by simpa only [ClassItem.spelling, List.append_assoc, token_head_append] using caret)
      low d t]
    change walk ⟨.inside, false, d, t⟩ upper.spelling = _
    exact class_token (by intro h; cases h) (by intro h; cases h) high d t

private theorem item_head_append (item : ClassItem) (rest : List Char) :
    (item.spelling ++ rest).head? = item.spelling.head? := by
  cases item <;> simp only [ClassItem.spelling, List.append_assoc, token_head_append]

private theorem class_items {policy : Policy} {p : ClassPosition} {items : List ClassItem} {set : CharClass}
    (inside : p ≠ .outside) (nonempty : items ≠ [])
    (caret : p = .opened → (items.flatMap ClassItem.spelling).head? ≠ some '^')
    (accepted : classItems policy (firstItem p) items = .ok set) (d t : Nat) :
    walk ⟨p, false, d, t⟩ (items.flatMap ClassItem.spelling) = ⟨.inside, false, d, t⟩ := by
  induction items generalizing p set with
  | nil => contradiction
  | cons item rest ih =>
    have sub :
        ∃ head tail, item.meaning policy (firstItem p) = .ok head ∧
          classItems policy false rest = .ok tail := by
      cases h : item.meaning policy (firstItem p) with
      | ok head =>
        cases ts : classItems policy false rest with
        | ok tail => exact ⟨head, tail, rfl, rfl⟩
        | error _ =>
          cases item <;> simp [classItems, h, ts, bind, Except.bind, throw, throwThe] at accepted
          split at accepted <;> contradiction
      | error _ =>
        cases item <;> simp [classItems, h, bind, Except.bind, throw, throwThe] at accepted
        split at accepted <;> contradiction
    obtain ⟨_, _, head, tail⟩ := sub
    rw [List.flatMap_cons, walk_append,
      class_item inside (by simpa only [List.flatMap_cons, item_head_append] using caret) head d t]
    cases rest with
    | nil => rfl
    | cons item next =>
      exact ih (by intro h; cases h) (by simp) (by intro h; cases h) tail

private theorem balanced_class {policy : Policy} {negated : Bool} {items : List ClassItem} {set : CharClass}
    (accepted : bracket policy negated items = .ok set) :
    Balanced (.bracket negated items : Form).spelling 0 := by
  have nonempty : items ≠ [] := by
    intro empty
    subst items
    simp [bracket] at accepted
  have okay : (!negated && (items.flatMap ClassItem.spelling).head? == some '^') = false := by
    cases head : (!negated && (items.flatMap ClassItem.spelling).head? == some '^')
    · rfl
    · simp [bracket, nonempty, head] at accepted
  have parts : ∃ pieces, classItems policy true items = .ok pieces := by
    cases h : classItems policy true items with
    | ok pieces => exact ⟨pieces, rfl⟩
    | error _ => simp [bracket, nonempty, okay, h, Except.map] at accepted
  obtain ⟨pieces, parts⟩ := parts
  intro d t ht
  rw [Nat.add_zero, Nat.max_eq_left ht]
  cases negated
  · rw [Form.spelling]
    change walk ⟨.opened, false, d, t⟩ (items.flatMap ClassItem.spelling ++ [']']) = _
    rw [walk_append, class_items (by intro h; cases h) nonempty (by simpa using okay) parts d t]
    rfl
  · rw [Form.spelling]
    change walk ⟨.negated, false, d, t⟩ (items.flatMap ClassItem.spelling ++ [']']) = _
    rw [walk_append, class_items (by intro h; cases h) nonempty (by intro h; cases h) parts d t]
    rfl

private theorem accepted_parts {policy : Policy} {parts : List Form} {meanings}
    (accepted : interpretList policy parts = .ok meanings) :
    ∀ form ∈ parts, ∃ meaning, interpret policy form = .ok meaning := by
  induction parts generalizing meanings with
  | nil => simp
  | cons first rest ih =>
    simp only [interpretList, bind, Except.bind] at accepted
    split at accepted <;> try contradiction
    rename_i meaning head
    split at accepted <;> try contradiction
    rename_i tailMeanings tail
    intro form member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨meaning, head⟩
    · exact ih tail form member

private theorem balanced_forms (parts : List Form)
    (accepted : ∀ form ∈ parts, Balanced form.spelling form.groupDepth) :
    Balanced (parts.flatMap Form.spelling) (Form.groupDepths parts) ∧
      Balanced (List.intercalate ['|'] (parts.map Form.spelling)) (Form.groupDepths parts) := by
  induction parts with
  | nil => simpa [Form.groupDepths] using And.intro balanced_nil balanced_nil
  | cons first rest ih =>
    have head := accepted first List.mem_cons_self
    have tail := ih (fun form mem => accepted form (List.mem_cons_of_mem _ mem))
    refine ⟨?_, ?_⟩
    · simpa only [List.flatMap_cons, Form.groupDepths] using balanced_append head tail.1
    · cases rest with
      | nil => simpa [Form.groupDepths] using head
      | cons second rest =>
        have bar : Balanced ['|'] 0 := balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
        simpa only [List.map_cons, List.intercalate_cons_cons, Form.groupDepths, Nat.zero_max, List.append_assoc] using
          balanced_append head (balanced_append bar tail.2)

theorem balanced_form (policy : Policy) (form : Form) {resolved : PublicAst CharClass}
    (accepted : interpret policy form = .ok resolved) : Balanced form.spelling form.groupDepth := by
  cases eq : form with
  | raw ch =>
    rw [eq] at accepted
    simp only [interpret] at accepted
    split at accepted <;> try contradiction
    rename_i ordinaryChar
    simpa [Form.spelling, Form.groupDepth] using (balanced_plain ch (by cases hc : ordinary ch <;> simp_all))
  | escaped ch => simpa [Form.spelling, Form.groupDepth] using balanced_escape ch
  | dot | startAnchor | endAnchor =>
    simp only [Form.spelling, Form.groupDepth] <;> try contradiction
    all_goals exact balanced_scalar _ (by decide) (by decide) (by decide) (by decide)
  | bracket negated items =>
    simp only [Form.groupDepth] <;> try contradiction
    simp only [eq, interpret] at accepted
    cases h : bracket policy negated items with
    | error _ => simp [h, Except.map] at accepted
    | ok set => exact balanced_class h
  | group body =>
    simp only [eq, interpret] at accepted
    simp only [Form.spelling, Form.groupDepth] <;> try contradiction
    exact balanced_group (balanced_form policy body accepted)
  | «repeat» body q =>
    simp only [eq, interpret, bind, Except.bind, throw, throwThe] at accepted
    split at accepted <;> try contradiction
    split at accepted <;> try contradiction
    rename_i result bodyOK
    split at accepted <;> try contradiction
    rename_i bounds quantifierOK
    simp only [Form.spelling, Form.groupDepth] <;> try contradiction
    exact balanced_append_zero (balanced_form policy body bodyOK) (balanced_quantifier quantifierOK)
  | concat parts | alt parts =>
    simp only [eq, interpret, bind, Except.bind, throw, throwThe] at accepted
    split at accepted <;> try contradiction
    split at accepted <;> try contradiction
    rename_i meanings subforms
    have all := balanced_forms parts fun child mem =>
      let ⟨_, okay⟩ := accepted_parts subforms child mem
      have smaller := List.sizeOf_lt_of_mem mem
      balanced_form policy child okay
    simp only [Form.spelling, Form.groupDepth] <;> try contradiction
    first | exact all.1 | exact all.2
termination_by sizeOf form
decreasing_by all_goals simp_wf; all_goals simp_all; all_goals omega

theorem deepest_form {policy : Policy} {form : Form} {resolved : PublicAst CharClass}
    (h : interpret policy form = .ok resolved) :
    deepest (String.ofList form.spelling) = form.groupDepth := by
  rw [deepest_eq, String.toList_ofList]
  have balanced := balanced_form policy form h 0 0 (Nat.le_refl _)
  simpa [initial] using congrArg State.top balanced

end RegexRel.SourceMatch.Nesting
