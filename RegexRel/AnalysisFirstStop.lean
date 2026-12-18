module

public import RegexRel.AnalysisAttempt

@[expose] public section
namespace RegexRel.AnalysisFirstStop

open AnalysisAttempt

structure Test where
  now : Nat
  size : Nat
  known : Bool

/-- This total reference path includes counterfactual steps beyond the first
refusal. It is computed from the unrestricted prefix states. -/
def tests (clock : Nat → Nat) : Nat → Finset (List Nat) → List (List Nat) → List Test
  | _, _, [] => []
  | k, seen, key :: keys =>
    ⟨clock k,seen.card,decide (key ∈ seen)⟩ :: tests clock (k+1) (insert key seen) keys

def Good (cap d : Nat) (x : Test) : Prop :=
  x.now < d ∧ (x.known = true ∨ x.size < cap)

def AtStop (cap d : Nat) : List Test → Outcome → Prop
  | [], reason => reason = .proceed
  | x :: _, .timedOut => d ≤ x.now
  | x :: _, .atCapacity => x.now < d ∧ x.known = false ∧ cap ≤ x.size
  | _ :: _, .proceed => False

def first (cap d : Nat) : Nat → List Test → Nat × Outcome
  | k, [] => (k,.proceed)
  | k, x :: xs =>
    if d ≤ x.now then (k,.timedOut)
    else if x.known = false ∧ cap ≤ x.size then (k,.atCapacity)
    else first cap d (k+1) xs

theorem length_tests (clock : Nat → Nat) (k : Nat) (seen : Finset (List Nat)) (keys : List (List Nat)) :
    (tests clock k seen keys).length = keys.length := by
  induction keys generalizing k seen <;> simp [tests, *]

theorem next {cap d x} (good : Good cap d x) (k : Nat) (xs : List Test) :
    first cap d k (x :: xs) = first cap d (k+1) xs := by
  unfold Good at good
  rw [first]
  split
  · omega
  · split
    · grind
    · rfl

def Earliest (cap d k : Nat) (xs : List Test) (i : Nat) (reason : Outcome) : Prop :=
  ∃ before after, xs = before ++ after ∧ i = k + before.length ∧
    (∀ x ∈ before, Good cap d x) ∧ AtStop cap d after reason

theorem sound (cap d k : Nat) (xs : List Test) :
    Earliest cap d k xs (first cap d k xs).1 (first cap d k xs).2 := by
  induction xs generalizing k with
  | nil => exact ⟨[],[],rfl,rfl,by simp,rfl⟩
  | cons x xs ih =>
    rw [first]
    split
    · rename_i late
      exact ⟨[],x::xs,rfl,rfl,by simp,late⟩
    · rename_i live
      split
      · rename_i cut
        exact ⟨[],x::xs,rfl,rfl,by simp,Nat.lt_of_not_ge live,cut⟩
      · rename_i fits
        obtain ⟨a,b,h,e,g,stop⟩ := ih (k+1)
        refine ⟨x::a,b,by simp [h],by simp [e]; omega,?_,stop⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · unfold Good
          grind
        · exact g _ mem

theorem unique {cap d k xs i reason} (atFirst : Earliest cap d k xs i reason) :
    first cap d k xs = (i,reason) := by
  obtain ⟨a,b,rfl,rfl,g,stop⟩ := atFirst
  induction a generalizing k with
  | nil =>
    cases b with
    | nil => simp [AtStop] at stop; simp [first,stop]
    | cons x xs =>
      cases reason with
      | proceed => exact (show False from stop).elim
      | timedOut => simp [AtStop] at stop; simp [first,stop]
      | atCapacity =>
        simp only [AtStop] at stop
        simp [first,Nat.not_le.mpr stop.1,stop.2.1,stop.2.2]
  | cons x a ih =>
    rw [List.cons_append, next (g x (by simp)), ih (k := k+1) (fun y mem => g y (List.mem_cons_of_mem _ mem))]
    simp only [List.length_cons, Prod.mk.injEq, and_true]
    omega

theorem first_iff (cap d k : Nat) (xs : List Test) (i : Nat) (reason : Outcome) :
    first cap d k xs = (i,reason) ↔ Earliest cap d k xs i reason := by
  refine ⟨fun eq => ?_,unique⟩
  have h := sound cap d k xs
  rwa [eq] at h

end RegexRel.AnalysisFirstStop
