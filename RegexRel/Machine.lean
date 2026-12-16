module

public import Mathlib.Computability.DFA

@[expose] public section

/-!
# Executable deterministic machines

The state carrier is deliberately unrestricted here. Finite automata and symbolic
residual algorithms can share the same run semantics without assuming that the
set of syntactically reachable residuals is finite.
-/

namespace RegexRel

universe u v w

structure Machine (α : Type u) (σ : Type v) where
  start : σ
  step : σ → α → σ
  accept : σ → Bool

namespace Machine

variable {α : Type u} {σ : Type v} {τ : Type w}

def runFrom (M : Machine α σ) (q : σ) : List α → σ
  | [] => q
  | a :: word => M.runFrom (M.step q a) word

def run (M : Machine α σ) (word : List α) : σ := M.runFrom M.start word

def accepts (M : Machine α σ) (word : List α) : Bool := M.accept (M.run word)

@[simp] theorem runFrom_nil (M : Machine α σ) (q : σ) : M.runFrom q [] = q := rfl

@[simp] theorem runFrom_cons (M : Machine α σ) (q : σ) (a : α) (word : List α) :
    M.runFrom q (a :: word) = M.runFrom (M.step q a) word := rfl

theorem runFrom_append (M : Machine α σ) (q : σ) (left right : List α) :
    M.runFrom q (left ++ right) = M.runFrom (M.runFrom q left) right := by
  induction left generalizing q with
  | nil => rfl
  | cons a word ih => exact ih (M.step q a)

def product (A : Machine α σ) (B : Machine α τ) : Machine α (σ × τ) where
  start := (A.start, B.start)
  step p a := (A.step p.1 a, B.step p.2 a)
  accept p := A.accept p.1 && B.accept p.2

@[simp] theorem product_runFrom (A : Machine α σ) (B : Machine α τ)
    (p : σ × τ) (word : List α) :
    (A.product B).runFrom p word = (A.runFrom p.1 word, B.runFrom p.2 word) := by
  induction word generalizing p with
  | nil => rfl
  | cons a word ih => exact ih _

@[simp] theorem product_run (A : Machine α σ) (B : Machine α τ) (word : List α) :
    (A.product B).run word = (A.run word, B.run word) :=
  product_runFrom A B _ word

def toDFA (M : Machine α σ) : DFA α σ where
  start := M.start
  step := M.step
  accept := {q | M.accept q = true}

@[simp] theorem toDFA_evalFrom (M : Machine α σ) (q : σ) (word : List α) :
    M.toDFA.evalFrom q word = M.runFrom q word := by
  induction word generalizing q with
  | nil => rfl
  | cons a word ih => exact ih _

@[simp] theorem toDFA_accepts (M : Machine α σ) (word : List α) :
    word ∈ M.toDFA.accepts ↔ M.accepts word = true := by
  change M.accept (M.toDFA.evalFrom M.start word) = true ↔ _
  rw [toDFA_evalFrom]
  rfl

end Machine
end RegexRel
