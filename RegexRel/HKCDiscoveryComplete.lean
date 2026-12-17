module

public import RegexRel.HKCClosureComplete
public import RegexRel.RustAntichainInclusion
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace RegexRel.HKCDiscoveryComplete

open HKC HKCClosureComplete

variable {α σ : Type} [DecidableEq σ]

def Agree (N : FinNFA α σ) (p : Pair σ) : Prop :=
  ∀ w, N.AcceptsSet p.1 w ↔ N.AcceptsSet p.2 w

def successor (N : FinNFA α σ) (p : Pair σ) (a : α) : Pair σ :=
  (N.post p.1 a,N.post p.2 a)

def enqueue (N : FinNFA α σ) (letters : List α) (p : Pair σ) : List (Pair σ) :=
  letters.map (successor N p)

theorem successor_agrees (N : FinNFA α σ) (p : Pair σ) (a : α) (sem : Agree N p) :
    Agree N (successor N p a) := by
  intro w
  exact (N.acceptsSet_cons p.1 a w).symm.trans ((sem (a :: w)).trans (N.acceptsSet_cons p.2 a w))

omit [DecidableEq σ] in
theorem terminal_agrees (N : FinNFA α σ) (p : Pair σ) (sem : Agree N p) :
    N.acceptSet p.1 = N.acceptSet p.2 :=
  Bool.eq_iff_iff.mpr (by simpa only [N.acceptsSet_nil] using sem [])

def Discharged (rel : Relation σ) (todo : List (Pair σ)) (p : Pair σ) : Prop :=
  Generated rel p.1 p.2 ∨ p ∈ todo

def Obligations (N : FinNFA α σ) (letters : List α) (rel : Relation σ)
    (todo : List (Pair σ)) (initial : Pair σ) : Prop :=
  Discharged rel todo initial ∧
    ∀ p ∈ rel, N.acceptSet p.1 = N.acceptSet p.2 ∧
      ∀ a ∈ letters, Discharged rel todo (successor N p a)

theorem discharge_pop {r r' : Relation σ} {todo extra : List (Pair σ)} {head p : Pair σ}
    (sub : ∀ q ∈ r, q ∈ r') (covered : Generated r' head.1 head.2)
    (old : Discharged r (head :: todo) p) : Discharged r' (todo ++ extra) p := by
  rcases old with done | pending
  · exact Or.inl (generated_mono sub done)
  · rcases List.mem_cons.mp pending with rfl | still
    · exact Or.inl covered
    · exact Or.inr (List.mem_append_left _ still)

theorem obligations_skip (N : FinNFA α σ) (letters : List α) (rel : Relation σ)
    (todo : List (Pair σ)) (head initial : Pair σ)
    (covered : Generated rel head.1 head.2)
    (old : Obligations N letters rel (head :: todo) initial) :
    Obligations N letters rel todo initial := by
  have keep (p) (hp : Discharged rel (head :: todo) p) : Discharged rel todo p := by
    simpa only [List.append_nil] using
      (discharge_pop (extra := []) (fun _ h => h) covered hp)
  exact ⟨keep _ old.1,fun p hp => ⟨(old.2 p hp).1,fun a ha => keep _ ((old.2 p hp).2 a ha)⟩⟩

theorem obligations_extend (N : FinNFA α σ) (letters : List α) (rel new : Relation σ)
    (todo : List (Pair σ)) (head initial : Pair σ)
    (sub : ∀ p ∈ rel, p ∈ new) (member : head ∈ new)
    (shape : ∀ p ∈ new, p = head ∨ p ∈ rel)
    (equal : N.acceptSet head.1 = N.acceptSet head.2)
    (old : Obligations N letters rel (head :: todo) initial) :
    Obligations N letters new (todo ++ enqueue N letters head) initial := by
  have keep (p) (hp : Discharged rel (head :: todo) p) :
      Discharged new (todo ++ enqueue N letters head) p :=
    discharge_pop sub (Generated.equation head member) hp
  refine ⟨keep _ old.1,?_⟩
  intro p hp
  rcases shape p hp with rfl | before
  · refine ⟨equal,fun a ha => Or.inr (List.mem_append_right _ ?_)⟩
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · exact ⟨(old.2 p before).1,fun a ha => keep _ ((old.2 p before).2 a ha)⟩

theorem obligations_checked [Fintype α] [Fintype σ]
    (N : FinNFA α σ) (letters : List α) (all : ∀ a, a ∈ letters) (rel : Relation σ)
    (initial : Pair σ) (fuel : Nat) (enough : Fintype.card σ ≤ fuel)
    (ready : Obligations N letters rel [] initial) :
    HKC.check N fuel rel initial.1 initial.2 = true := by
  have resolve (p : Pair σ) (h : Discharged rel [] p) :
      congruent fuel rel p.1 p.2 = true :=
    (congruent_iff_generated rel p.1 p.2 fuel enough).mpr
      (h.elim id (fun impossible => False.elim (List.not_mem_nil impossible)))
  apply decide_eq_true
  exact ⟨resolve _ ready.1,fun p hp => ⟨(ready.2 p hp).1,fun a => resolve _ ((ready.2 p hp).2 a (all a))⟩⟩

section Finite
variable [Fintype σ]

def remaining (letters : List α) (todo : List (Pair σ)) (rel : Relation σ) : Nat :=
  todo.length + (Fintype.card (Pair σ) - rel.toFinset.card) * letters.length

omit [Fintype σ] in
theorem fresh_relation (rel : Relation σ) (p : Pair σ)
    (fresh : ¬ Generated rel p.1 p.2) : p ∉ rel :=
  fun present => fresh (.equation p present)

theorem remaining_skip (letters : List α) (p : Pair σ) (todo : List (Pair σ)) (rel : Relation σ) :
    remaining letters todo rel + 1 = remaining letters (p :: todo) rel := by
  simp [remaining]
  omega

omit [Fintype σ] in
theorem relation_growth (rel new : Relation σ) (p : Pair σ)
    (absent : p ∉ rel) (form : new.toFinset = insert p rel.toFinset) :
    new.toFinset.card = rel.toFinset.card + 1 := by
  rw [form,Finset.card_insert_of_notMem (fun h => absent (List.mem_toFinset.mp h))]

theorem remaining_extend (N : FinNFA α σ) (letters : List α) (p : Pair σ)
    (todo : List (Pair σ)) (rel new : Relation σ) (growth : new.toFinset.card = rel.toFinset.card + 1) :
    remaining letters (todo ++ enqueue N letters p) new + 1 =
      remaining letters (p :: todo) rel := by
  have bound := Finset.card_le_univ new.toFinset
  have one : Fintype.card (Pair σ) - rel.toFinset.card =
      (Fintype.card (Pair σ) - new.toFinset.card) + 1 := by omega
  simp only [remaining,List.length_cons,List.length_append,enqueue,List.length_map,one,Nat.add_mul,
    Nat.one_mul]
  omega

theorem discover_checked [Fintype α] [LinearOrder α] (N : FinNFA α σ)
    (closureFuel searchFuel : Nat) (closureEnough : Fintype.card σ ≤ closureFuel)
    (initial : Pair σ) (todo : List (Pair σ)) (rel : Relation σ)
    (queued : ∀ p ∈ todo, Agree N p)
    (obligations : Obligations N (Finset.univ.sort (· ≤ ·)) rel todo initial)
    (enough : remaining (Finset.univ.sort (· ≤ ·) : List α) todo rel ≤ searchFuel) :
    HKC.check N closureFuel (discover N closureFuel searchFuel todo rel) initial.1 initial.2 = true := by
  let letters : List α := Finset.univ.sort (· ≤ ·)
  have all (a : α) : a ∈ letters := (Finset.mem_sort _).mpr (Finset.mem_univ _)
  induction searchFuel generalizing todo rel with
  | zero =>
      cases todo with
      | nil => exact obligations_checked N letters all rel initial closureFuel closureEnough obligations
      | cons head more =>
          have steps := remaining_skip letters head more rel
          change remaining letters (head :: more) rel ≤ 0 at enough
          omega
  | succ gas ih =>
      cases todo with
      | nil => exact obligations_checked N letters all rel initial closureFuel closureEnough obligations
      | cons head more =>
          have tail (p) (hp : p ∈ more) := queued p (List.mem_cons_of_mem _ hp)
          have headAgrees := queued head List.mem_cons_self
          have eq := terminal_agrees N head headAgrees
          have closure := congruent_iff_generated rel head.1 head.2 closureFuel closureEnough
          by_cases skip : congruent closureFuel rel head.1 head.2 = true
          · rw [discover,ite_eq_left skip]
            apply ih more rel tail (obligations_skip N letters rel more head initial (closure.mp skip) obligations)
            have steps := remaining_skip letters head more rel
            change remaining letters more rel ≤ gas
            change remaining letters (head :: more) rel ≤ gas+1 at enough
            omega
          · rw [discover,ite_eq_right skip,ite_eq_left eq]
            let new := head :: rel
            have fresh := fresh_relation rel head (fun h => skip (closure.mpr h))
            have growth := relation_growth rel new head fresh (by simp [new,List.toFinset_cons])
            have steps := remaining_extend N letters head more rel new growth
            have safe (p) (hp : p ∈ more ++ enqueue N letters head) : Agree N p := by
              rcases List.mem_append.mp hp with before | next
              · exact tail _ before
              · obtain ⟨a,_,rfl⟩ := List.mem_map.mp next
                exact successor_agrees N head a headAgrees
            have next := obligations_extend N letters rel new more head initial
              (fun p h => List.mem_cons_of_mem _ h) List.mem_cons_self
              (fun p h => List.mem_cons.mp h) eq obligations
            apply ih _ _ safe next
            change remaining letters (more ++ enqueue N letters head) new ≤ gas
            change remaining letters (head :: more) rel ≤ gas+1 at enough
            omega

theorem discover_complete [Fintype α] [LinearOrder α] (N : FinNFA α σ)
    (left right : Finset σ) (closureFuel searchFuel : Nat)
    (closureEnough : Fintype.card σ ≤ closureFuel)
    (searchEnough : 1 + Fintype.card (Pair σ) * Fintype.card α ≤ searchFuel) :
    verifyEquivalence N closureFuel searchFuel left right = true ↔ Agree N (left,right) := by
  refine ⟨fun yes w => verifyEquivalence_sound N closureFuel searchFuel left right yes w,?_⟩
  intro yes
  exact discover_checked N closureFuel searchFuel closureEnough (left,right) [(left,right)] []
    (fun _ hp => List.mem_singleton.mp hp ▸ yes)
    ⟨Or.inr List.mem_cons_self,fun _ absent => False.elim (List.not_mem_nil absent)⟩
    (by simpa [remaining] using searchEnough)

theorem discover_inclusion_complete [Fintype α] [LinearOrder α] (N : FinNFA α σ)
    (left right : Finset σ) (closureFuel searchFuel : Nat)
    (closureEnough : Fintype.card σ ≤ closureFuel)
    (searchEnough : 1 + Fintype.card (Pair σ) * Fintype.card α ≤ searchFuel) :
    verifyInclusion N closureFuel searchFuel left right = true ↔
      ∀ w, N.AcceptsSet left w → N.AcceptsSet right w := by
  rw [verifyInclusion,discover_complete N (left ∪ right) right closureFuel searchFuel closureEnough searchEnough]
  constructor
  · intro h w accept
    exact (h w).mp ((N.acceptsSet_union left right w).mpr (Or.inl accept))
  · intro h w
    exact (N.acceptsSet_union left right w).trans ⟨fun both => both.elim (h w) id,Or.inr⟩

/-- A representative either gives the same post on every set, or this
scalar has no transition in either half of the combined automaton. -/
def Covers (N : FinNFA α σ) (letters : List α) : Prop :=
  ∀ a, (∃ r ∈ letters, ∀ s, N.post s a = N.post s r) ∨ ∀ s, N.post s a = ∅

theorem exhausted_agrees (N : FinNFA α σ) (letters : List α) (cover : Covers N letters)
    (rel : Relation σ) (initial : Pair σ)
    (ready : Obligations N letters rel [] initial) : Agree N initial := by
  have discharged (p : Pair σ) (h : Discharged rel [] p) : Generated rel p.1 p.2 :=
    h.elim id (fun impossible => False.elim (List.not_mem_nil impossible))
  have interpret (w : List α) {p : Pair σ} (gen : Generated rel p.1 p.2)
      (all : ∀ q ∈ rel, N.AcceptsSet q.1 w ↔ N.AcceptsSet q.2 w) :
      N.AcceptsSet p.1 w ↔ N.AcceptsSet p.2 w :=
    congruent_sound N (Fintype.card σ) rel p.1 p.2 w all
      ((congruent_iff_generated rel _ _ _ (Nat.le_refl _)).mpr gen)
  have sound (w : List α) : ∀ p ∈ rel, N.AcceptsSet p.1 w ↔ N.AcceptsSet p.2 w := by
    induction w with
    | nil =>
      intro p hp
      rw [N.acceptsSet_nil,N.acceptsSet_nil,(ready.2 p hp).1]
    | cons a w ih =>
      intro p hp
      rw [N.acceptsSet_cons,N.acceptsSet_cons]
      rcases cover a with ⟨r,hr,same⟩ | dead
      · rw [same p.1,same p.2]
        exact interpret w (discharged (successor N p r) ((ready.2 p hp).2 r hr)) ih
      · rw [dead p.1,dead p.2]
  exact fun w => interpret w (discharged initial ready.1) (sound w)

def Reached (N : FinNFA α σ) (initial p : Pair σ) : Prop :=
  ∃ w, p = (N.toMachine.runFrom initial.1 w,N.toMachine.runFrom initial.2 w)

omit [Fintype σ] in
theorem reached_next (N : FinNFA α σ) (initial p : Pair σ) (letter : α)
    (path : Reached N initial p) : Reached N initial (successor N p letter) := by
  obtain ⟨w,rfl⟩ := path
  exact ⟨w ++ [letter],by simp [Machine.runFrom_append,Machine.runFrom,successor,FinNFA.toMachine]⟩

omit [Fintype σ] in
theorem reached_mismatch (N : FinNFA α σ) (initial p : Pair σ)
    (path : Reached N initial p) (mismatch : N.acceptSet p.1 ≠ N.acceptSet p.2) :
    ¬ Agree N initial := by
  obtain ⟨w,rfl⟩ := path
  intro all
  apply mismatch
  exact Bool.eq_iff_iff.mpr ((N.subset_run_spec _ w).trans ((all w).trans (N.subset_run_spec _ w).symm))

structure SourceLimits where
  deadline : Nat
  sample : Nat → Nat
  cap : Nat

inductive SourceResult (σ : Type) where
  | exhausted (rel : Relation σ) (slots : Nat)
  | mismatch (pair : Pair σ) (slots : Nat)
  | timeout (slots : Nat)
  | stateLimit (slots : Nat)
  | fuelLimit (slots : Nat)

/-- The consumed count plus the queue length is the arena length. The clock
and strict cap are tested at the head. A useful equation appends one full
row of children, including duplicates, before the next observation. -/
def sourceRun (N : FinNFA α σ) (letters : List α) (limits : SourceLimits) :
    Nat → Nat → List (Pair σ) → Relation σ → SourceResult σ
  | _, consumed, [], rel => .exhausted rel consumed
  | fuel, consumed, p :: todo, rel =>
      let slots := consumed + (p :: todo).length
      if limits.deadline ≤ limits.sample consumed then .timeout slots
      else if limits.cap < slots then .stateLimit slots
      else match fuel with
      | 0 => .fuelLimit slots
      | gas+1 =>
        if sourceClosure rel p.1 = sourceClosure rel p.2 then
          sourceRun N letters limits gas (consumed+1) todo rel
        else if N.acceptSet p.1 ≠ N.acceptSet p.2 then .mismatch p slots
        else sourceRun N letters limits gas (consumed+1) (todo ++ enqueue N letters p) (rel ++ [p])

def ResultSpec (N : FinNFA α σ) (initial : Pair σ) (allocated : Nat) : SourceResult σ → Prop
  | .exhausted _ slots => Agree N initial ∧ slots ≤ allocated
  | .mismatch _ slots => ¬ Agree N initial ∧ slots ≤ allocated
  | _ => False

theorem sourceRun_complete (N : FinNFA α σ) (letters : List α) (cover : Covers N letters)
    (limits : SourceLimits) (allocated : Nat) (clock : ∀ i, limits.sample i < limits.deadline)
    (fuel consumed : Nat) (initial : Pair σ) (todo : List (Pair σ)) (rel : Relation σ)
    (paths : ∀ p ∈ todo, Reached N initial p)
    (obligations : Obligations N letters rel todo initial)
    (enough : remaining letters todo rel ≤ fuel)
    (cap : consumed + remaining letters todo rel ≤ limits.cap)
    (memory : consumed + remaining letters todo rel ≤ allocated) :
    ResultSpec N initial allocated (sourceRun N letters limits fuel consumed todo rel) := by
  induction fuel generalizing consumed todo rel with
  | zero =>
    cases todo with
    | nil => exact ⟨exhausted_agrees N letters cover rel initial obligations,by omega⟩
    | cons p todo =>
        have more := remaining_skip letters p todo rel
        omega
  | succ gas ih =>
    cases todo with
    | nil => exact ⟨exhausted_agrees N letters cover rel initial obligations,by omega⟩
    | cons p todo =>
      have path := paths p List.mem_cons_self
      have tail (q) (hq : q ∈ todo) := paths q (List.mem_cons_of_mem _ hq)
      have localRoom : (p :: todo).length ≤ remaining letters (p :: todo) rel := by
        simp [remaining]
      rw [sourceRun,ite_eq_right (Nat.not_le.mpr (clock consumed)),
        ite_eq_right (show ¬ limits.cap < consumed + (p :: todo).length by omega)]
      have closure := source_congruent_iff rel p.1 p.2
      by_cases skip : sourceClosure rel p.1 = sourceClosure rel p.2
      · rw [ite_eq_left skip]
        have step := remaining_skip letters p todo rel
        exact ih _ _ _ tail
          (obligations_skip N letters rel todo p initial (closure.mp skip) obligations)
          (by omega) (by omega) (by omega)
      · rw [ite_eq_right skip]
        by_cases mismatch : N.acceptSet p.1 ≠ N.acceptSet p.2
        · rw [ite_eq_left mismatch]
          exact ⟨reached_mismatch N initial p path mismatch,by omega⟩
        · rw [ite_eq_right mismatch]
          let new := rel ++ [p]
          have growth := relation_growth rel new p (fresh_relation rel p (fun h => skip (closure.mpr h)))
            (by simp [new,List.toFinset_append])
          have step := remaining_extend N letters p todo rel new growth
          have nextPaths (q) (hq : q ∈ todo ++ enqueue N letters p) : Reached N initial q := by
            rcases List.mem_append.mp hq with old | child
            · exact tail q old
            · obtain ⟨a,_,rfl⟩ := List.mem_map.mp child
              exact reached_next N initial p a path
          have next := obligations_extend N letters rel new todo p initial
            (fun q h => List.mem_append_left _ h) (List.mem_append_right _ List.mem_cons_self)
            (fun q h => (List.mem_append.mp h).elim Or.inr (fun h => Or.inl (List.mem_singleton.mp h)))
            (of_not_not mismatch) obligations
          exact ih _ _ new nextPaths next (by omega) (by omega) (by omega)

def arenaBudget (σ : Type) [DecidableEq σ] [Fintype σ] (fanout : Nat) : Nat :=
  1 + Fintype.card (Pair σ) * fanout

theorem source_budget_contract (N : FinNFA α σ) (letters : List α) (cover : Covers N letters)
    (limits : SourceLimits) (clock : ∀ i, limits.sample i < limits.deadline)
    (initial : Pair σ) (fuel allocated : Nat)
    (enough : arenaBudget σ letters.length ≤ fuel)
    (cap : arenaBudget σ letters.length ≤ limits.cap)
    (memory : arenaBudget σ letters.length ≤ allocated) :
    ResultSpec N initial allocated (sourceRun N letters limits fuel 0 [initial] []) := by
  have budget : remaining letters [initial] [] = arenaBudget σ letters.length := by
    simp [remaining,arenaBudget]
  apply sourceRun_complete N letters cover limits allocated clock fuel 0 initial [initial] []
  · rintro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨[],rfl⟩
  · exact ⟨Or.inr List.mem_cons_self,fun _ absent => False.elim (List.not_mem_nil absent)⟩
  · exact budget ▸ enough
  · simpa only [Nat.zero_add,budget] using cap
  · simpa only [Nat.zero_add,budget] using memory

end Finite

section Combined
open RustPreparedNfa
variable {n m : Nat}

def leftSet (m : Nat) (s : Finset (Fin n)) : Finset (Fin (n+m)) := s.map (leftSlot n m)

def rightSet (n : Nat) (s : Finset (Fin m)) : Finset (Fin (n+m)) := s.map (rightSlot n m)

def splitSlot (q : Fin (n+m)) : Fin n ⊕ Fin m :=
  if small : q.val < n then .inl ⟨q.val,small⟩
  else .inr ⟨q.val - n,by have qlt := q.isLt; omega⟩

@[simp] theorem split_left (q : Fin n) : splitSlot (leftSlot n m q) = .inl q := by
  rw [splitSlot,dite_eq_left (show (leftSlot n m q).val < n from q.isLt)]
  rfl

@[simp] theorem split_right (q : Fin m) : splitSlot (rightSlot n m q) = .inr q := by
  rw [splitSlot,dite_eq_right (show ¬ (rightSlot n m q).val < n from by
    change ¬ n + q.val < n
    omega)]
  congr
  change n + q.val - n = q.val
  omega

theorem split_total (q : Fin (n+m)) :
    (∃ l, leftSlot n m l = q) ∨ ∃ r, rightSlot n m r = q := by
  by_cases small : q.val < n
  · exact Or.inl ⟨⟨q.val,small⟩,Fin.ext rfl⟩
  · right
    have qlt := q.isLt
    refine ⟨⟨q.val - n,by omega⟩,Fin.ext ?_⟩
    change n + (q.val - n) = q.val
    omega

def combined (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m)) : FinNFA α (Fin (n+m)) where
  start := leftSet m A.start ∪ rightSet n B.start
  step q c := match splitSlot q with
    | .inl l => leftSet m (A.step l c)
    | .inr r => rightSet n (B.step r c)
  accept q := match splitSlot q with
    | .inl l => A.accept l
    | .inr r => B.accept r

@[simp] theorem combined_left_step (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (q : Fin n) (c : α) : (combined A B).step (leftSlot n m q) c = leftSet m (A.step q c) := by
  simp [combined]

@[simp] theorem combined_right_step (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (q : Fin m) (c : α) : (combined A B).step (rightSlot n m q) c = rightSet n (B.step q c) := by
  simp [combined]

theorem combined_left_path (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (q : Fin n) (w : List α) :
    (combined A B).AcceptsFrom (leftSlot n m q) w ↔ A.AcceptsFrom q w := by
  induction w generalizing q with
  | nil => simp [FinNFA.AcceptsFrom,combined]
  | cons c w ih =>
    simp only [FinNFA.AcceptsFrom,combined_left_step,leftSet]
    constructor
    · rintro ⟨r,hr,rest⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hr
      exact ⟨v,hv,(ih v).mp rest⟩
    · rintro ⟨v,hv,rest⟩
      exact ⟨_,Finset.mem_map.mpr ⟨v,hv,rfl⟩,(ih v).mpr rest⟩

theorem combined_right_path (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (q : Fin m) (w : List α) :
    (combined A B).AcceptsFrom (rightSlot n m q) w ↔ B.AcceptsFrom q w := by
  induction w generalizing q with
  | nil => simp [FinNFA.AcceptsFrom,combined]
  | cons c w ih =>
    simp only [FinNFA.AcceptsFrom,combined_right_step,rightSet]
    constructor
    · rintro ⟨r,hr,rest⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hr
      exact ⟨v,hv,(ih v).mp rest⟩
    · rintro ⟨v,hv,rest⟩
      exact ⟨_,Finset.mem_map.mpr ⟨v,hv,rfl⟩,(ih v).mpr rest⟩

theorem combined_left_accepts (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (s : Finset (Fin n)) (w : List α) :
    (combined A B).AcceptsSet (leftSet m s) w ↔ A.AcceptsSet s w := by
  constructor
  · rintro ⟨q,hq,hw⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hq
    exact ⟨r,hr,(combined_left_path A B r w).mp hw⟩
  · rintro ⟨q,hq,hw⟩
    exact ⟨_,Finset.mem_map.mpr ⟨q,hq,rfl⟩,(combined_left_path A B q w).mpr hw⟩

theorem combined_right_accepts (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m))
    (s : Finset (Fin m)) (w : List α) :
    (combined A B).AcceptsSet (rightSet n s) w ↔ B.AcceptsSet s w := by
  constructor
  · rintro ⟨q,hq,hw⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hq
    exact ⟨r,hr,(combined_right_path A B r w).mp hw⟩
  · rintro ⟨q,hq,hw⟩
    exact ⟨_,Finset.mem_map.mpr ⟨q,hq,rfl⟩,(combined_right_path A B q w).mpr hw⟩

def initialPair (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m)) (inclusion : Bool) :
    Pair (Fin (n+m)) :=
  let ia := leftSet m A.start
  let ib := rightSet n B.start
  (if inclusion then ia ∪ ib else ia,ib)

theorem initialPair_packed (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m)) (inclusion : Bool) :
    let ia := combine (encode A.start) (clear m)
    let ib := combine (clear n) (encode B.start)
    initialPair A B inclusion = (decode (if inclusion then union ia ib else ia),decode ib) := by
  cases inclusion <;> simp [initialPair,combine,decode_union,decode_encode,decode_clear,leftSet,rightSet]

theorem initial_equivalence (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m)) :
    Agree (combined A B) (initialPair A B false) ↔
      ∀ w, A.toMachine.accepts w = true ↔ B.toMachine.accepts w = true := by
  simp only [Agree,initialPair,Bool.false_eq_true,ite_false,combined_left_accepts,combined_right_accepts,
    FinNFA.subset_accepts_spec]

theorem initial_inclusion (A : FinNFA α (Fin n)) (B : FinNFA α (Fin m)) :
    Agree (combined A B) (initialPair A B true) ↔
      ∀ w, A.toMachine.accepts w = true → B.toMachine.accepts w = true := by
  simp only [Agree,initialPair,ite_true,FinNFA.acceptsSet_union,combined_left_accepts,
    combined_right_accepts,FinNFA.subset_accepts_spec]
  exact ⟨fun h w left => (h w).mp (Or.inl left),
    fun h w => ⟨fun either => either.elim (h w) id,Or.inr⟩⟩

end Combined

section Prepared
open RustNfaArena RustPreparedNfa RustAntichainInclusion

private theorem live_edge {rs : Resources} {nfa : Nfa} (wf : NfaWF rs nfa)
    (q : Fin nfa.states.length) (c : Scalar) (t : Fin nfa.states.length)
    (edge : t ∈ (preparedMachine nfa).step q c) :
    ∃ l ∈ sourceLabels nfa, RustResidualAlgebra.Reg.label l c = true := by
  have branch := (deltaOf_correct wf c q t).mp edge
  rw [εNFA.mem_εClosure_iff_exists] at branch
  obtain ⟨target,direct,_⟩ := branch
  obtain ⟨e,he,_,interval⟩ := (interpret_edge_iff wf q target (some c)).mp direct
  exact ⟨e.label.val,edge_in_labels nfa q e he,(label_hit c _).mpr interval⟩

theorem source_cover_letter {ra rb : Resources} {a b : Nfa}
    (awf : NfaWF ra a) (bwf : NfaWF rb b) (c : Scalar) :
    let N := combined (preparedMachine a) (preparedMachine b)
    let letters := RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)
    (∃ r ∈ letters, r.val ≤ c.val ∧ ∀ s, N.post s c = N.post s r) ∨ ∀ s, N.post s c = ∅ := by
  let A := preparedMachine a
  let B := preparedMachine b
  let labels := sourceLabels a ++ sourceLabels b
  by_cases live : ∃ l ∈ labels, RustResidualAlgebra.Reg.label l c = true
  · obtain ⟨r,hr,earlier,uniform⟩ := RustDerivativeSearch.representative_sound labels c live
    have rows (q : Fin (a.states.length + b.states.length)) :
        (combined A B).step q c = (combined A B).step q r := by
      rcases split_total q with ⟨left,rfl⟩ | ⟨right,rfl⟩
      · rw [combined_left_step,combined_left_step,
          prepared_step_uniform awf r c (fun l hl => uniform l (List.mem_append_left _ hl))]
      · rw [combined_right_step,combined_right_step,
          prepared_step_uniform bwf r c (fun l hl => uniform l (List.mem_append_right _ hl))]
    exact Or.inl ⟨r,hr,earlier,fun s => by
      unfold FinNFA.post
      congr 1
      funext q
      exact rows q⟩
  · right
    intro s
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hit
    obtain ⟨q,_,target⟩ := Finset.mem_biUnion.mp hit
    change t ∈ (combined A B).step q c at target
    rcases split_total q with ⟨l,rfl⟩ | ⟨r,rfl⟩
    · rw [combined_left_step] at target
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp target
      obtain ⟨label,hl,matchLabel⟩ := live_edge awf l c v hv
      exact live ⟨label,List.mem_append_left _ hl,matchLabel⟩
    · rw [combined_right_step] at target
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp target
      obtain ⟨label,hl,matchLabel⟩ := live_edge bwf r c v hv
      exact live ⟨label,List.mem_append_right _ hl,matchLabel⟩

theorem source_cover {ra rb : Resources} {a b : Nfa} (awf : NfaWF ra a) (bwf : NfaWF rb b) :
    Covers (combined (preparedMachine a) (preparedMachine b))
      (RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)) := by
  intro c
  rcases source_cover_letter awf bwf c with ⟨r,hr,_,same⟩ | dead
  · exact Or.inl ⟨r,hr,same⟩
  · exact Or.inr dead

theorem prepared_source_budget_contract {ra rb : Resources} {a b : Nfa}
    (awf : NfaWF ra a) (bwf : NfaWF rb b)
    (inclusion : Bool) (limits : SourceLimits) (clock : ∀ i, limits.sample i < limits.deadline)
    (fuel allocated : Nat) :
    let letters := RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)
    let bound := arenaBudget (Fin (a.states.length + b.states.length)) letters.length
    let A := preparedMachine a
    let B := preparedMachine b
    let initial := initialPair A B inclusion
    bound ≤ fuel → bound ≤ limits.cap → bound ≤ allocated →
      ResultSpec (combined A B) initial allocated
        (sourceRun (combined A B) letters limits fuel 0 [initial] []) :=
  source_budget_contract _ _ (source_cover awf bwf) limits clock _ fuel allocated

end Prepared

end RegexRel.HKCDiscoveryComplete
