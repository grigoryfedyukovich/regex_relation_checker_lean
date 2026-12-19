module

public import RegexRel.MatchRelD3MirDagCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

open RustPartialDag (Dag eager attachTail)
open RustResidualAlgebra (Reg)

def Present (s : State) (ptr : Address) (tail : Reg) : Prop :=
  if tail = .eps then ptr ∈ s.epsilon else (ptr,tail) ∈ s.tailed

instance (s : State) (ptr : Address) (tail : Reg) : Decidable (Present s ptr tail) := by
  unfold Present
  infer_instance

def install (ptr : Address) (tail : Reg) (s : State) : State :=
  if tail = .eps then {s with epsilon := insert ptr s.epsilon}
  else {s with tailed := insert (ptr,tail) s.tailed}

theorem eps_tag (tail : Reg) : tag tail = 1 ↔ tail = .eps := by cases tail <;> simp [tag]

theorem null_tag (r : Reg) : tag r = 0 ↔ r = .null := by cases r <;> simp [tag]

theorem captured_visit (ptr : Address) (tail : Reg) (s : State) :
    visit capturedWalk ptr tail s = (decide (¬Present s ptr tail),install ptr tail s) := by
  simp only [visit,show capturedWalk.memoEpsTag = 1 from rfl,eps_tag,Present,install]
  split <;> simp_all

theorem install_seen (ptr : Address) (tail : Reg) (s : State) :
    (install ptr tail s).seen = s.seen := by
  unfold install
  split <;> rfl

theorem install_already (ptr : Address) (tail : Reg) (s : State) (old : Present s ptr tail) :
    install ptr tail s = s := by
  by_cases ep : tail = .eps
  · simp [install,ep,Finset.insert_eq_of_mem (show ptr ∈ s.epsilon from by simpa [Present,ep] using old)]
  · simp [install,ep,
      Finset.insert_eq_of_mem (show (ptr,tail) ∈ s.tailed from by simpa [Present,ep] using old)]

theorem present_install (s : State) (p q : Address) (u v : Reg) :
    Present (install p u s) q v ↔ (q = p ∧ v = u) ∨ Present s q v := by
  by_cases up : u = .eps <;> by_cases vp : v = .eps
  · simp [Present,install,up,vp]
  · simp [Present,install,up,vp]
  · subst v
    simp [Present,install,up,Ne.symm up]
  · simp [Present,install,up,vp,Prod.mk.injEq]

def contribution (g : Dag) (ptr : Address) (tail : Reg) : Finset Reg :=
  attachTail (eager g ptr.id) tail

/-- Only completed smaller allocations are required to be valid.
Pending entries are at larger ranks, where the recursive body cannot
test them. The group key is distinct from its owner's node key. -/
def Valid (g : Dag) (bound : Nat) (s : State) : Prop :=
  ∀ ptr tail, ptr.rank < bound → Present s ptr tail → contribution g ptr tail ⊆ s.seen

structure Effect (g : Dag) (bound : Nat) (before after : State) (terms : Finset Reg) : Prop where
  valid : Valid g bound after
  frame : ∀ ptr tail, bound ≤ ptr.rank → (Present after ptr tail ↔ Present before ptr tail)
  seen : after.seen = before.seen ∪ terms

theorem frame_present {s t : State} (eps : s.epsilon = t.epsilon) (pending : s.tailed = t.tailed)
    (ptr : Address) (tail : Reg) : Present s ptr tail ↔ Present t ptr tail := by
  simp only [Present,eps,pending]

theorem Effect.stable {g bound s} (valid : Valid g bound s) : Effect g bound s s ∅ :=
  ⟨valid,fun _ _ _ => Iff.rfl,(Finset.union_empty _).symm⟩

theorem Effect.seen_mono {g bound before after terms} (ran : Effect g bound before after terms) :
    before.seen ⊆ after.seen := by rw [ran.seen]; exact Finset.subset_union_left

theorem Effect.extend {g low high before after terms} (ran : Effect g low before after terms)
    (bound : low ≤ high) (prior : Valid g high before) : Effect g high before after terms := by
  refine ⟨?_,fun ptr tail fits => ran.frame ptr tail (bound.trans fits),ran.seen⟩
  intro ptr tail within found
  by_cases inner : ptr.rank < low
  · exact ran.valid ptr tail inner found
  · exact (prior ptr tail within ((ran.frame ptr tail (Nat.le_of_not_gt inner)).mp found)).trans ran.seen_mono

theorem Effect.compose {g bound s t u a b} (first : Effect g bound s t a)
    (second : Effect g bound t u b) : Effect g bound s u (a ∪ b) := by
  refine ⟨second.valid,fun ptr tail within =>
    (second.frame ptr tail within).trans (first.frame ptr tail within),?_⟩
  rw [second.seen, first.seen, Finset.union_assoc]

theorem entered_exact (g : Dag) (bound : Nat) (ptr : Address) (tail : Reg)
    (s : State) (walk : State → State) (within : ptr.rank < bound) (good : Valid g bound s)
    (descend : ∀ before, Valid g ptr.rank before →
      Effect g ptr.rank before (walk before) (contribution g ptr tail)) :
    Effect g bound s (entered capturedWalk true ptr tail s walk) (contribution g ptr tail) := by
  by_cases old : Present s ptr tail
  · have skip : entered capturedWalk true ptr tail s walk = s := by
      simp [entered,captured_visit,old,install_already ptr tail s old]
    rw [skip]
    exact ⟨good,fun _ _ _ => Iff.rfl,(Finset.union_eq_left.mpr (good ptr tail within old)).symm⟩
  · have next : entered capturedWalk true ptr tail s walk = walk (install ptr tail s) := by
      simp [entered,captured_visit,old]
    let marked := install ptr tail s
    have below : Valid g ptr.rank marked := by
      intro slot context smaller found
      rcases (present_install s ptr slot tail context).mp found with ⟨rfl,_⟩ | existed
      · exact False.elim ((Nat.lt_irrefl _) smaller)
      · rw [show marked.seen = s.seen from install_seen ..]
        exact good slot context (smaller.trans within) existed
    have descended := descend marked below
    have resultSeen : (walk marked).seen = s.seen ∪ contribution g ptr tail := by
      rw [descended.seen]
      exact congrArg (· ∪ contribution g ptr tail) (install_seen ptr tail s)
    rw [next]
    refine ⟨?_,?_,resultSeen⟩
    · intro slot context admissible after
      by_cases lower : slot.rank < ptr.rank
      · exact descended.valid slot context lower after
      · have installed := (descended.frame slot context (Nat.le_of_not_gt lower)).mp after
        rcases (present_install s ptr slot tail context).mp installed with ⟨rfl,rfl⟩ | existed
        · rw [resultSeen]
          exact Finset.subset_union_right
        · rw [resultSeen]
          exact (good slot context admissible existed).trans Finset.subset_union_left
    · intro slot context upper
      refine (descended.frame slot context (within.le.trans upper)).trans ?_
      have different : slot ≠ ptr := by
        rintro rfl
        exact (Nat.not_lt_of_ge upper) within
      simp only [marked,present_install,different,false_and,false_or]

end RegexRel.MatchRelD3MirDag
