module

public import RegexRel.SourceMatch.SizeCount
public import RegexRel.SourceMatch.Trust.SizeOperands10

/-! Execution of the size checker after translating the selected MIR CFG.
The calls to the standard library have their word, option, and list semantics.
The depth addition is mathematical addition on reachable frames: it follows
comparison with the AST bound, and `depth + 1` fits in a word there. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SizeRun10

open RustAstAdapter (Expr)
open MatchRelG3CliEndpoint (wordMax)

def finish (op : Compare) (cap count : Nat) : Except Size.Refusal Nat :=
  if op.eval count cap then .error .stateLimit else .ok count

theorem finish_gt (cap count : Nat) : finish .gt cap count = Size.finish cap count := by
  by_cases h : count ≤ cap
  · simp [finish, Compare.eval, Size.finish, h, Nat.not_lt_of_ge h]
  · simp [finish, Compare.eval, Size.finish, h, Nat.lt_of_not_ge h]

private theorem finish_gt_fun (cap : Nat) : finish .gt cap = Size.finish cap :=
  funext (finish_gt cap)

def repeatArgs (f : Flow) (lo : Nat) (hi : Option Nat) : Nat × Nat :=
  match hi with
  | some hi => (f.closedCopies.eval lo hi, f.closedJoints.eval hi lo)
  | none => (f.openCopies.eval lo f.openMinimum, f.openJoints)

def repeatWord (f : Flow) (body copies joints : Nat) : Except Size.Refusal Nat := do
  let built ← Size.finish wordMax (f.repeatMul.eval body copies)
  let joined ← Size.finish wordMax (f.repeatJoints.eval built joints)
  Size.finish wordMax (f.repeatEnd.eval joined f.terminal)

def sumWord (f : Flow) (cap total child : Nat) : Except Size.Refusal Nat := do
  let next ← Size.finish wordMax (f.sumAdd.eval total child)
  finish f.sumCap cap next

def executeRepeat (f : Flow) (cap body copies joints : Nat) : Except Size.Refusal Nat :=
  repeatWord f body copies joints >>= finish f.countCap cap

private theorem bind_assoc_result {α β γ ε : Type} (x : Except ε α)
    (f : α → Except ε β) (g : β → Except ε γ) :
    (x >>= f) >>= g = x >>= fun y => f y >>= g := by cases x <;> rfl

theorem repeat_steps (cap body copies joints : Nat) :
    executeRepeat canonical cap body copies joints =
      (do
        let built ← Size.finish wordMax (body * copies)
        let joined ← Size.finish wordMax (built + joints)
        let total ← Size.finish wordMax (joined + 2)
        Size.finish cap total) := by
  simp only [executeRepeat, repeatWord, canonical, Binary.eval, finish_gt_fun, bind_assoc_result]

theorem repeat_canonical (cap body copies joints : Nat) :
    executeRepeat canonical cap body copies joints =
      Size.finish (min cap wordMax) (body * copies + joints + 2) :=
  (repeat_steps cap body copies joints).trans (Size.repeat_checked cap body copies joints)

theorem depth_increment_fits {depth : Nat} (h : depth ≤ Size.maxAstDepth) :
    depth + 1 ≤ wordMax :=
  Nat.le_trans (Nat.add_le_add_right h 1) (by decide)

mutual
  def count (f : Flow) (maxDepth cap depth : Nat) (e : Expr) : Except Size.Refusal Nat :=
    if f.depth.eval depth maxDepth then .error .depthLimit
    else
      (match e with
      | .concat [] _ => sum f maxDepth cap depth f.altSeed []
      | .concat (first :: rest) _ => sum f maxDepth cap depth f.concatSeed (first :: rest)
      | .alt parts _ => sum f maxDepth cap depth f.altSeed parts
      | .repeat body lo hi _ =>
        let args := repeatArgs f lo hi
        let bodyResult := if f.skip.eval args.1 f.skipAt then .ok f.skippedBody
          else count f maxDepth cap (f.repeatDepth.eval depth f.repeatOffset) body
        bodyResult >>= fun n => repeatWord f n args.1 args.2
      | .empty _ | .literal _ _ | .charSet _ _ | .anchorStart _ | .anchorEnd _ => .ok f.leaf) >>=
        finish f.countCap cap
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  /-- The iterator returns its seed as-is when the slice is empty. Its caller
  applies the final comparison, including on this path. -/
  def sum (f : Flow) (maxDepth cap parentDepth total : Nat) (parts : List Expr) : Except Size.Refusal Nat :=
    match parts with
    | [] => .ok total
    | child :: rest => do
      let n ← count f maxDepth cap (f.sumDepth.eval parentDepth f.sumOffset) child
      let next ← sumWord f cap total n
      sum f maxDepth cap parentDepth next rest
  termination_by sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

private theorem repeatArgs_canonical (lo : Nat) (hi : Option Nat) :
    repeatArgs canonical lo hi = (Size.copies lo hi, Size.joints lo hi) := by
  cases hi <;> simp [repeatArgs, canonical, Binary.eval, Size.copies, Size.joints]

private theorem sumWord_canonical {cap : Nat} (word : cap ≤ wordMax) (total child : Nat) :
    sumWord canonical cap total child = Size.finish cap (total + child) := by
  simpa only [sumWord, canonical, Binary.eval, finish_gt_fun, Nat.min_eq_left word] using
    Size.finish_checked cap (total + child)

mutual
  theorem count_canonical {cap : Nat} (word : cap ≤ wordMax) (depth : Nat) (e : Expr) :
      count canonical Size.maxAstDepth cap depth e = Size.countStates cap depth e := by
    by_cases h : depth ≤ Size.maxAstDepth
    · cases e with
      | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
        simp [count, Size.countStates, canonical, Compare.eval, Nat.not_lt_of_ge h, h, finish_gt, bind, Except.bind]
      | concat parts span =>
        cases parts with
        | nil => simp [count, sum, Size.countStates, canonical, Compare.eval, Nat.not_lt_of_ge h, h, finish_gt, bind, Except.bind]
        | cons first rest =>
          simpa only [count, Size.countStates, canonical, Compare.eval, Nat.not_lt_of_ge h,
            decide_false, Bool.false_eq_true, ite_false, h, ite_true, finish_gt_fun] using
              sum_canonical word depth 0 (first :: rest)
      | alt parts span =>
        simpa only [count, Size.countStates, canonical, Compare.eval, Nat.not_lt_of_ge h,
          decide_false, Bool.false_eq_true, ite_false, h, ite_true, finish_gt_fun] using
            sum_canonical word depth 2 parts
      | «repeat» body lo hi span =>
        simp only [count, Size.countStates, h, ite_true, canonical,
          Compare.eval, Nat.not_lt_of_ge h, decide_false, Bool.false_eq_true, ite_false,
          Binary.eval, decide_eq_true_eq, bind_assoc_result]
        change ((if (repeatArgs canonical lo hi).1 = 0 then .ok 0 else
          count canonical Size.maxAstDepth cap (depth + 1) body) >>= fun n =>
            executeRepeat canonical cap n (repeatArgs canonical lo hi).1
              (repeatArgs canonical lo hi).2) = _
        rw [repeatArgs_canonical]
        have arith (n : Nat) := repeat_canonical cap n (Size.copies lo hi) (Size.joints lo hi)
        by_cases zero : Size.copies lo hi = 0
        · simp only [zero, ite_true]
          change executeRepeat canonical cap 0 0 (Size.joints lo hi) = _
          simpa only [zero, Nat.mul_zero, Nat.zero_add, Nat.min_eq_left word] using arith 0
        · have counted := count_canonical word (depth + 1) body
          simp only [zero, ite_false, counted]
          congr 1
          funext n
          simpa only [Nat.min_eq_left word] using arith n
    · rw [count.eq_def, Size.countStates.eq_def]
      simp [canonical, Compare.eval, Nat.lt_of_not_ge h, h]
  termination_by sizeOf e
  decreasing_by all_goals (simp_wf <;> omega)

  theorem sum_canonical {cap : Nat} (word : cap ≤ wordMax) (depth total : Nat) (parts : List Expr) :
      (sum canonical Size.maxAstDepth cap depth total parts >>= Size.finish cap) =
        Size.sumStates cap (depth + 1) total parts := by
    cases parts with
    | nil => simp [sum, Size.sumStates, bind, Except.bind]
    | cons first rest =>
      rw [sum, Size.sumStates]
      simp only [canonical, Binary.eval, bind_assoc_result]
      change (count canonical Size.maxAstDepth cap (depth + 1) first >>= fun n =>
        sumWord canonical cap total n >>= fun next =>
          sum canonical Size.maxAstDepth cap depth next rest >>= Size.finish cap) = _
      rw [count_canonical word (depth + 1) first]
      congr 1
      funext n
      rw [sumWord_canonical word]
      congr 1
      funext next
      exact sum_canonical word depth next rest
  termination_by sizeOf parts
  decreasing_by all_goals (simp_wf <;> omega)
end

end RegexRel.SourceMatch.Trust.SizeRun10
