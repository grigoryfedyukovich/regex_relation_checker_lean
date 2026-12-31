import RegexRel.OneReader.AnchorListEntry

/-! All branches of the recursive compiled anchor checker, with explicit
call-depth and per-frame block budgets. The independent model appears only
in the conclusion, not as an implementation callback. -/
namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested isAnchor AnchorError)
open RustSourceCandidates (subexprs)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem length_size (xs : List Expr) : xs.length ≤ sizeOf xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.cons.sizeOf_spec]
    omega

def Correct (img : Array String) (x : Expr) : Prop :=
  ∀ blocks depth : Nat, 5 * sizeOf x + 11 ≤ blocks → sizeOf x ≤ depth →
    execute img blocks depth (encoded x) = some (readResult (nested x))

theorem execute_succ {img : Array String} {blocks d : Nat} {x : Expr}
    (ok : nestedCheck img = true) :
    execute img blocks (d+1) (encoded x) = runBody img (execute img blocks d) blocks x := by
  simp only [execute,ok,↓reduceIte,runBody]

theorem nonzero_size (x : Expr) : 0 < sizeOf x := by
  cases x <;> simp

theorem linked {img : Array String} (ok : nestedCheck img = true)
    (n : FrontendErrors.newCheck img = true) (u : FrontendErrors.unsupportedCheck img = true)
    (x : Expr) : Correct img x := by
  induction x using Expr.rec (motive_2 := fun xs => ∀ x ∈ xs, Correct img x) with
  | nil =>
    rename_i y mem
    cases mem
  | cons x xs ih ihs =>
    rename_i y mem
    rcases List.mem_cons.mp mem with h | h
    · rw [h]; exact ih
    · exact ihs _ h
  | empty sp =>
    intro blocks depth budget deep
    cases depth with
    | zero => have := nonzero_size (.empty sp); omega
    | succ d =>
      rw [execute_succ ok]
      have h := run_empty img (execute img blocks d) sp (blocks-3)
      rw [show blocks-3+3=blocks by omega] at h
      simpa [nested,subexprs,isAnchor,readResult] using h
  | literal c sp =>
    intro blocks depth budget deep
    cases depth with
    | zero => have := nonzero_size (.literal c sp); omega
    | succ d =>
      rw [execute_succ ok]
      have h := run_literal img (execute img blocks d) c sp (blocks-3)
      rw [show blocks-3+3=blocks by omega] at h
      simpa [nested,subexprs,isAnchor,readResult] using h
  | charSet c sp =>
    intro blocks depth budget deep
    cases depth with
    | zero => have := nonzero_size (.charSet c sp); omega
    | succ d =>
      rw [execute_succ ok]
      have h := run_charset img (execute img blocks d) c sp (blocks-3)
      rw [show blocks-3+3=blocks by omega] at h
      simpa [nested,subexprs,isAnchor,readResult] using h
  | anchorStart sp =>
    intro blocks depth budget deep
    cases depth with
    | zero => have := nonzero_size (.anchorStart sp); omega
    | succ d =>
      rw [execute_succ ok]
      have h := run_anchor n u (execute img blocks d) sp (blocks-4) true
      rw [show blocks-4+4=blocks by omega] at h
      simpa [nested,subexprs,isAnchor,readResult,RustAstAdapter.Expr.span] using h
  | anchorEnd sp =>
    intro blocks depth budget deep
    cases depth with
    | zero => have := nonzero_size (.anchorEnd sp); omega
    | succ d =>
      rw [execute_succ ok]
      have h := run_anchor n u (execute img blocks d) sp (blocks-4) false
      rw [show blocks-4+4=blocks by omega] at h
      simpa [nested,subexprs,isAnchor,readResult,RustAstAdapter.Expr.span] using h
  | «repeat» body lo hi sp ih =>
    intro blocks depth budget deep
    have smaller : sizeOf body < sizeOf (.repeat body lo hi sp : Expr) := by
      rw [Expr.repeat.sizeOf_spec]; omega
    cases depth with
    | zero => omega
    | succ d =>
      rw [execute_succ ok, nested_repeat]
      have child := ih blocks d (by omega) (by omega)
      have h := run_repeat img (execute img blocks d) body lo hi sp (blocks-5) _ child
      rw [show blocks-5+5=blocks by omega] at h
      exact h
  | concat xs sp ih =>
    intro blocks depth budget deep
    have bigger : sizeOf xs < sizeOf (.concat xs sp : Expr) := by
      rw [Expr.concat.sizeOf_spec]; omega
    cases depth with
    | zero => omega
    | succ d =>
      rw [execute_succ ok,nested_concat]
      have children : ∀ x ∈ xs, execute img blocks d (encoded x) = some (readResult (nested x)) := by
        intro x hx
        have lt := List.sizeOf_lt_of_mem hx
        exact ih x hx blocks d (by omega) (by omega)
      have len := length_size xs
      have h := run_list img (execute img blocks d) xs sp true (blocks-(5*xs.length+11)) children
      rw [show blocks-(5*xs.length+11)+5*xs.length+11=blocks by omega] at h
      exact h
  | alt xs sp ih =>
    intro blocks depth budget deep
    have bigger : sizeOf xs < sizeOf (.alt xs sp : Expr) := by
      rw [Expr.alt.sizeOf_spec]; omega
    cases depth with
    | zero => omega
    | succ d =>
      rw [execute_succ ok,nested_alt]
      have children : ∀ x ∈ xs, execute img blocks d (encoded x) = some (readResult (nested x)) := by
        intro x hx
        have lt := List.sizeOf_lt_of_mem hx
        exact ih x hx blocks d (by omega) (by omega)
      have len := length_size xs
      have h := run_list img (execute img blocks d) xs sp false (blocks-(5*xs.length+11)) children
      rw [show blocks-(5*xs.length+11)+5*xs.length+11=blocks by omega] at h
      exact h

/-- Directly stated version for the row ledger and later composition. -/
theorem full_exact {img : Array String} (ok : nestedCheck img = true)
    (n : FrontendErrors.newCheck img = true) (u : FrontendErrors.unsupportedCheck img = true)
    (x : Expr) (blocks depth : Nat)
    (budget : 5 * sizeOf x + 11 ≤ blocks) (deep : sizeOf x ≤ depth) :
    execute img blocks depth (encoded x) = some (readResult (nested x)) :=
  linked ok n u x blocks depth budget deep

end RegexRel.OneReader.AnchorReader
