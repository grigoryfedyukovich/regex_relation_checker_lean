module

public import RegexRel.RustNfaCompile
public import RegexRel.MatchRelG3CliEndpointCaptured

@[expose] public section

namespace RegexRel.SourceMatch.Size

open RustAstAdapter (Expr)
open RustNfaCompile (plan plans stateCost)
open MatchRelG3CliEndpoint (wordMax)

inductive Refusal where
  | depthLimit
  | stateLimit
  deriving DecidableEq, Repr

def maxAstDepth : Nat := 3 * (128 + 1) + 1

def copies (lo : Nat) : Option Nat → Nat
  | none => max lo 1
  | some hi => max lo hi

def joints (lo : Nat) : Option Nat → Nat
  | none => 1
  | some hi => hi - lo

/-- The multiplication and additions in a repeat are nondecreasing in
their intermediate results. The final check subsumes their overflow checks. -/
def finish (limit count : Nat) : Except Refusal Nat :=
  if count ≤ limit then .ok count else .error .stateLimit

mutual
  /-- Depth begins at one. The repeat visits its body only when the builder
  allocates at least one copy. -/
  def countStates (limit depth : Nat) (e : Expr) : Except Refusal Nat :=
    if depth ≤ maxAstDepth then
      match e with
      | .concat [] _ => finish limit 2
      | .concat (first :: rest) _ => sumStates limit (depth + 1) 0 (first :: rest)
      | .alt parts _ => sumStates limit (depth + 1) 2 parts
      | .repeat body lo hi _ =>
        if copies lo hi = 0 then finish limit (joints lo hi + 2)
        else do
          let n ← countStates limit (depth + 1) body
          finish limit (n * copies lo hi + joints lo hi + 2)
      | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => finish limit 2
    else .error .depthLimit
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  /-- The depth argument is the depth of each child. A sum checks the
  updated total before proceeding to the next child. -/
  def sumStates (limit depth total : Nat) (parts : List Expr) : Except Refusal Nat :=
    match parts with
    | [] => finish limit total
    | child :: rest => do
      let n ← countStates limit depth child
      let next ← finish limit (total + n)
      sumStates limit depth next rest
  termination_by sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

def required (e : Expr) (cap : Nat) : Except Refusal Nat :=
  countStates (min cap wordMax) 1 e

def astDepth (e : Expr) : Nat := (plan wordMax e).depth

mutual
  /-- The maximum relative depth across the branches visited when counting
  succeeds. A zero-copy repetition contributes only its own frame. -/
  def countDepth (e : Expr) : Nat :=
    match e with
    | .concat parts _ | .alt parts _ => sumDepth parts + 1
    | .repeat body lo hi _ => if copies lo hi = 0 then 1 else countDepth body + 1
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => 1
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  def sumDepth (parts : List Expr) : Nat :=
    match parts with
    | [] => 0
    | child :: rest => max (countDepth child) (sumDepth rest)
  termination_by sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem count_depth_positive (e : Expr) : 0 < countDepth e := by
  cases e <;> simp [countDepth]
  split <;> omega

mutual
  theorem count_depth_le : ∀ e : Expr, countDepth e ≤ astDepth e
    | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => by
      simp [countDepth, astDepth, plan]
    | .concat [] _ => by simp [countDepth, sumDepth, astDepth, plan]
    | .concat (first :: rest) _ => by
      simpa only [countDepth, astDepth, plan] using Nat.succ_le_succ (sum_depth_le (first :: rest))
    | .alt parts _ => by
      simpa only [countDepth, astDepth, plan] using Nat.succ_le_succ (sum_depth_le parts)
    | .repeat body lo hi _ => by
      have inner := count_depth_le body
      cases hi <;> simp only [countDepth, astDepth, plan] at inner ⊢ <;> split <;> omega
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  theorem sum_depth_le : ∀ parts : List Expr, sumDepth parts ≤ (plans wordMax parts).depth
    | [] => by simp [sumDepth, plans]
    | child :: rest => by
      have head := count_depth_le child
      have tail := sum_depth_le rest
      simp only [astDepth] at head
      simp only [sumDepth, plans]
      omega
  termination_by parts => sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem finish_ok {limit count n : Nat} :
    finish limit count = .ok n ↔ n = count ∧ count ≤ limit := by
  by_cases h : count ≤ limit
  · simp [finish, h, eq_comm]
  · simp [finish, h]

theorem finish_checked (cap count : Nat) :
    (finish wordMax count >>= finish cap) = finish (min cap wordMax) count := by
  by_cases word : count ≤ wordMax <;>
    simp [finish, word, Nat.le_min, bind, Except.bind]

theorem repeat_checked (cap body copyCount jointCount : Nat) :
    (do
      let built ← finish wordMax (body * copyCount)
      let joined ← finish wordMax (built + jointCount)
      let total ← finish wordMax (joined + 2)
      finish cap total) =
    finish (min cap wordMax) (body * copyCount + jointCount + 2) := by
  by_cases mul : body * copyCount ≤ wordMax
  · by_cases add : body * copyCount + jointCount ≤ wordMax
    · simpa only [finish, ite_eq_left mul, ite_eq_left add, bind, Except.bind] using
        finish_checked cap (body * copyCount + jointCount + 2)
    · have tooMany : ¬ body * copyCount + jointCount + 2 ≤ wordMax := by omega
      simp [finish, mul, add, Nat.le_min, tooMany, bind, Except.bind]
  · have tooMany : ¬ body * copyCount + jointCount + 2 ≤ wordMax := by omega
    simp [finish, mul, Nat.le_min, tooMany, bind, Except.bind]

private theorem bind_ok {result : Except Refusal Nat} {next : Nat → Except Refusal Nat} {n : Nat} :
    (result >>= next) = .ok n ↔ ∃ x, result = .ok x ∧ next x = .ok n := by
  cases result <;> simp [bind, Except.bind]

theorem repeat_cost (w : Nat) (body : Expr) (lo : Nat) (hi : Option Nat) (span : RustAstAdapter.Span) :
    stateCost w (.repeat body lo hi span) = stateCost w body * copies lo hi + joints lo hi + 2 := by
  cases hi with
  | none =>
    simp only [stateCost, plan, copies, joints, Nat.max_comm lo 1, Nat.mul_comm ((plan w body).states)]
    omega
  | some hi =>
    have count : max lo hi = lo + (hi - lo) := by omega
    simp only [stateCost, plan, copies, joints, count, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_comm lo (plan w body).states, Nat.mul_comm (hi - lo) (plan w body).states]
    omega

mutual
  theorem count_states_ok (limit depth : Nat) (e : Expr) (n : Nat) :
      countStates limit depth e = .ok n ↔
        depth + countDepth e ≤ maxAstDepth + 1 ∧ n = stateCost wordMax e ∧ n ≤ limit := by
    by_cases within : depth ≤ maxAstDepth
    · cases e with
      | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
        simp [countStates, within, finish_ok, countDepth, stateCost, plan, and_comm] <;> omega
      | concat parts span =>
        cases parts with
        | nil =>
          simp [countStates, within, finish_ok, countDepth, sumDepth, stateCost, plan,
            and_comm] <;> omega
        | cons first rest =>
          rw [countStates, ite_eq_left within, sum_states_ok]
          simp only [countDepth, stateCost, plan, Nat.zero_add]
          omega
      | alt parts span =>
        rw [countStates, ite_eq_left within, sum_states_ok]
        simp only [countDepth, stateCost, plan]
        omega
      | «repeat» body lo hi span =>
        rw [countStates, ite_eq_left within, repeat_cost, countDepth]
        by_cases zero : copies lo hi = 0
        · rw [ite_eq_left zero, ite_eq_left zero, finish_ok, zero, Nat.mul_zero, Nat.zero_add]
          omega
        · simp only [ite_eq_right zero, bind_ok, finish_ok]
          constructor
          · rintro ⟨value, counted, rfl, fit⟩
            obtain ⟨bodyDepth, rfl, _⟩ := (count_states_ok limit (depth + 1) body value).mp counted
            exact ⟨by omega, rfl, fit⟩
          · rintro ⟨bodyDepth, rfl, fit⟩
            have base := Nat.le_mul_of_pos_right (stateCost wordMax body) (Nat.pos_of_ne_zero zero)
            have child : stateCost wordMax body ≤ limit := by omega
            have counted := (count_states_ok limit (depth + 1) body (stateCost wordMax body)).mpr
              ⟨by omega, rfl, child⟩
            exact ⟨_, counted, rfl, fit⟩
    · have positive := count_depth_positive e
      rw [countStates.eq_def, ite_eq_right within]
      simp only [reduceCtorEq, false_iff]
      omega
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  theorem sum_states_ok (limit depth total : Nat) (parts : List Expr) (n : Nat) :
      sumStates limit depth total parts = .ok n ↔
        (sumDepth parts = 0 ∨ depth + sumDepth parts ≤ maxAstDepth + 1) ∧
        n = total + (plans wordMax parts).states ∧ n ≤ limit := by
    cases parts with
    | nil => simp [sumStates, finish_ok, plans, sumDepth] <;> omega
    | cons first rest =>
      simp only [sumStates, bind_ok, finish_ok, sumDepth, plans]
      have positive := count_depth_positive first
      constructor
      · rintro ⟨value, counted, next, ⟨rfl, _⟩, tail⟩
        obtain ⟨firstDepth, rfl, _⟩ := (count_states_ok limit depth first value).mp counted
        obtain ⟨tailDepth, rfl, bound⟩ := (sum_states_ok limit depth (total + stateCost wordMax first) rest n).mp tail
        exact ⟨by omega, by simp [stateCost, Nat.add_assoc], bound⟩
      · rintro ⟨shallow, rfl, fit⟩
        have headDepth : depth + countDepth first ≤ maxAstDepth + 1 := by omega
        have tailDepth : depth + sumDepth rest ≤ maxAstDepth + 1 := by omega
        have headFit : stateCost wordMax first ≤ limit := by unfold stateCost; omega
        have nextFit : total + stateCost wordMax first ≤ limit := by unfold stateCost; omega
        have counted := (count_states_ok limit depth first (stateCost wordMax first)).mpr ⟨headDepth, rfl, headFit⟩
        refine ⟨_, counted, _, ⟨rfl, nextFit⟩, (sum_states_ok ..).mpr ⟨Or.inr tailDepth, ?_, fit⟩⟩
        simp [stateCost, Nat.add_assoc]
  termination_by sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem required_visited_exact {e : Expr} {cap n : Nat} :
    required e cap = .ok n ↔ countDepth e ≤ 388 ∧ n = stateCost wordMax e ∧ n ≤ min cap wordMax := by
  rw [required, count_states_ok, maxAstDepth]
  omega

theorem required_sound {e : Expr} {cap n : Nat} (h : required e cap = .ok n) :
    n = stateCost wordMax e ∧ n ≤ cap :=
  let result := required_visited_exact.mp h
  ⟨result.2.1, Nat.le_trans result.2.2 (Nat.min_le_left ..)⟩

theorem required_iff {e : Expr} {cap : Nat} (word : cap ≤ wordMax) :
    (∃ n, required e cap = .ok n) ↔ countDepth e ≤ 388 ∧ stateCost wordMax e ≤ cap := by
  simp [required_visited_exact, Nat.min_eq_left word]

theorem required_exact {e : Expr} {cap n : Nat} (shallow : astDepth e ≤ 388) (word : cap ≤ wordMax) :
    required e cap = .ok n ↔ n = stateCost wordMax e ∧ n ≤ cap := by
  simp [required_visited_exact, Nat.le_trans (count_depth_le e) shallow, Nat.min_eq_left word]

theorem required_complete {e : Expr} {cap : Nat} (shallow : astDepth e ≤ 388)
    (word : cap ≤ wordMax) (fit : stateCost wordMax e ≤ cap) :
    required e cap = .ok (stateCost wordMax e) :=
  (required_exact shallow word).mpr ⟨rfl, fit⟩

theorem required_native_exact {e : Expr} {cap : UInt64} {n : Nat} (shallow : astDepth e ≤ 388) :
    required e cap.toNat = .ok n ↔ n = stateCost wordMax e ∧ n ≤ cap.toNat := by
  apply required_exact shallow
  have word := cap.toNat_lt
  change cap.toNat < 2 ^ 64 at word
  unfold wordMax
  omega

end RegexRel.SourceMatch.Size
