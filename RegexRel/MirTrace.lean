module

public import RegexRel.MirBlocks

@[expose] public section
namespace RegexRel.MirTrace

open MirBlocks

structure Machine (α : Type) where
  graph : Code
  act : Op → α → Option α
  test : Test → α → Bool

abbrev State (α : Type) := Nat × α
variable {α : Type}

def step (m : Machine α) (s : State α) : Option (State α) :=
  match m.graph s.1 with
  | .call op n => (m.act op s.2).map (fun t => (n,t))
  | .branch pred a b => some ((if m.test pred s.2 then b else a),s.2)
  | .trap | .ret => none

/-- Each label is checked against the current program counter.
The final state has not yet executed its own block. -/
def run (m : Machine α) : List Nat → State α → Option (State α)
  | [], s => some s
  | pc :: rest, s =>
    if s.1 = pc then (step m s).bind (run m rest) else none

def Ends (m : Machine α) (s : State α) (xs : List Nat) (t : State α) : Prop :=
  run m xs s = some t ∧ m.graph t.1 = .ret

theorem cons_iff {m : Machine α} {pc xs s t} :
    run m (pc :: xs) s = some t ↔
      s.1 = pc ∧ ∃ u, step m s = some u ∧ run m xs u = some t := by
  rw [run]
  split <;> simp_all only [Option.bind_eq_some_iff, true_and, false_and, reduceCtorEq]

theorem append (m : Machine α) (xs ys : List Nat) (s : State α) :
    run m (xs ++ ys) s = (run m xs s).bind (run m ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons pc xs ih =>
    rw [List.cons_append,run,run]
    split
    · cases step m s with
      | none => rfl
      | some u => exact ih u
    · rfl

theorem join {m : Machine α} {xs ys s t u}
    (left : run m xs s = some t) (right : run m ys t = some u) :
    run m (xs ++ ys) s = some u := by rw [append,left]; exact right

theorem edge {m : Machine α} {s t} (ok : step m s = some t) :
    t.1 ∈ successors (m.graph s.1) := by
  unfold step at ok
  cases h : m.graph s.1 <;> rw [h] at ok
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [successors]
  · cases ok
    simp only [successors,List.mem_cons,List.not_mem_nil,or_false]
    split <;> simp
  · contradiction
  · contradiction

theorem halted {m : Machine α} {s : State α} (stop : m.graph s.1 = .ret) :
    step m s = none := by simp [step,stop]

theorem unique {m : Machine α} {s xs ys t u}
    (left : Ends m s xs t) (right : Ends m s ys u) : xs = ys ∧ t = u := by
  induction xs generalizing s ys with
  | nil =>
    obtain ⟨runL,stop⟩ := left
    cases (Option.some.inj (show some s = some t from runL))
    cases ys with
    | nil => exact ⟨rfl, Option.some.inj right.1⟩
    | cons pc ys =>
      obtain ⟨_,v,h,_⟩ := cons_iff.mp right.1
      rw [halted stop] at h
      contradiction
  | cons pc xs ih =>
    obtain ⟨rflpc,v,h,tail⟩ := cons_iff.mp left.1
    cases ys with
    | nil =>
      obtain ⟨runR,stop⟩ := right
      cases (Option.some.inj (show some s = some u from runR))
      rw [halted stop] at h
      contradiction
    | cons qc ys =>
      obtain ⟨rflqc,w,h',tail'⟩ := cons_iff.mp right.1
      have eq := Option.some.inj (h.symm.trans h')
      subst w
      obtain ⟨e,f⟩ := ih ⟨tail,left.2⟩ ⟨tail',right.2⟩
      exact ⟨by rw [← rflpc, ← rflqc,e],f⟩

theorem in_bounds {m : Machine α} (graph : m.graph = MirBlocks.code) {s xs t}
    (valid : s.1 < 50 ∧ s.1 ≠ 11) (path : run m xs s = some t) :
    (∀ i ∈ xs, i < 50 ∧ i ≠ 11) ∧ t.1 < 50 ∧ t.1 ≠ 11 := by
  induction xs generalizing s with
  | nil =>
    cases (Option.some.inj (show some s = some t from path))
    exact ⟨by simp,valid⟩
  | cons pc xs ih =>
    obtain ⟨eq,u,h,tail⟩ := cons_iff.mp path
    have e := edge h
    rw [graph] at e
    obtain ⟨rest,fin⟩ := ih (valid_edge valid.1 e) tail
    subst pc
    exact ⟨by simpa only [List.forall_mem_cons] using And.intro valid rest,fin⟩

end RegexRel.MirTrace
