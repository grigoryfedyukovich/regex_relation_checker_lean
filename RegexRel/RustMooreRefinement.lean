module

public import RegexRel.RustDeterminize
public import RegexRel.Minimization

@[expose] public section

namespace RegexRel.RustMooreRefinement

variable {n : Nat} {Key : Type} [DecidableEq Key]

/-- A signature is interned at the first row with that key, in row-ID order.
This rank is the size of the key table immediately before insertion. -/
def matchingRows (key : Fin n → Key) (row : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => key j = key row

theorem matching_nonempty (key : Fin n → Key) (row : Fin n) : (matchingRows key row).Nonempty :=
  ⟨row,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

def firstRow (key : Fin n → Key) (row : Fin n) : Fin n :=
  (matchingRows key row).min' (matching_nonempty key row)

theorem first_row_matches (key : Fin n → Key) (row : Fin n) :
    key (firstRow key row) = key row := by
  have member : firstRow key row ∈ matchingRows key row :=
    Finset.min'_mem (matchingRows key row) (matching_nonempty key row)
  exact (Finset.mem_filter.mp member).2

theorem first_row_le (key : Fin n → Key) (row other : Fin n) (same : key other = key row) :
    firstRow key row ≤ other :=
  Finset.min'_le (matchingRows key row) other (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)

theorem first_row_eq (key : Fin n → Key) (a b : Fin n) :
    firstRow key a = firstRow key b ↔ key a = key b := by
  constructor
  · intro same
    rw [← first_row_matches key a,← first_row_matches key b,same]
  · intro same
    apply le_antisymm
    · exact first_row_le key a _ ((first_row_matches key b).trans same.symm)
    · exact first_row_le key b _ ((first_row_matches key a).trans same)

def earlierKeys (key : Fin n → Key) (before : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < before ∧ firstRow key i = i

def classID (key : Fin n → Key) (row : Fin n) : Nat :=
  (earlierKeys key (firstRow key row)).card

private theorem first_row_fixed (key : Fin n → Key) (row : Fin n) :
    firstRow key (firstRow key row) = firstRow key row :=
  (first_row_eq key _ _).mpr (first_row_matches key row)

private theorem earlier_keys_strict (key : Fin n → Key) (a b : Fin n)
    (first : firstRow key a < firstRow key b) : classID key a < classID key b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j small
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp small).2.1.trans first,(Finset.mem_filter.mp small).2.2⟩
  · intro equal
    have counted : firstRow key a ∈ earlierKeys key (firstRow key b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,first,first_row_fixed key a⟩
    rw [← equal] at counted
    exact (lt_irrefl _ (Finset.mem_filter.mp counted).2.1)

theorem class_eq_iff (key : Fin n → Key) (a b : Fin n) : classID key a = classID key b ↔ key a = key b := by
  rw [← first_row_eq key a b]
  constructor
  · intro same
    rcases lt_trichotomy (firstRow key a) (firstRow key b) with less | equal | greater
    · exact False.elim ((Nat.ne_of_lt (earlier_keys_strict key a b less)) same)
    · exact equal
    · exact False.elim ((Nat.ne_of_lt (earlier_keys_strict key b a greater)) same.symm)
  · intro equal
    simp only [classID,equal]

theorem numbering_depends_on_equalities {Other : Type} [DecidableEq Other]
    (key : Fin n → Key) (other : Fin n → Other)
    (same : ∀ a b, key a = key b ↔ other a = other b) :
    classID key = classID other := by
  have firsts (row : Fin n) : firstRow key row = firstRow other row := by
    apply le_antisymm
    · exact first_row_le key row _ ((same _ _).mpr (first_row_matches other row))
    · exact first_row_le other row _ ((same _ _).mp (first_row_matches key row))
  funext row
  unfold classID earlierKeys
  simp only [firsts]

variable {Alphabet : Type}

def signature (M : Machine Alphabet (Fin n)) (representatives : List Alphabet)
    (partition : Fin n → Nat) (row : Fin n) : Nat × List Nat :=
  (partition row, representatives.map fun c => partition (M.step row c))

def round (M : Machine Alphabet (Fin n)) (representatives : List Alphabet)
    (partition : Fin n → Nat) : Fin n → Nat :=
  classID (signature M representatives partition)

theorem round_equivalence (M : Machine Alphabet (Fin n)) (reps : List Alphabet)
    (p : Fin n → Nat) (a b : Fin n) :
    round M reps p a = round M reps p b ↔ p a = p b ∧
      ∀ c ∈ reps, p (M.step a c) = p (M.step b c) := by
  rw [round, class_eq_iff]
  simp only [signature,Prod.mk.injEq,List.map_inj_left]

def relationOf (p : Fin n → Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => p q.1 = p q.2

theorem round_subset (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (p : Fin n → Nat) :
    relationOf (round M reps p) ⊆ relationOf p := by
  intro pair member
  have equal := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (round_equivalence M reps p _ _).mp equal |>.1⟩

def IsCanonical (p : Fin n → Nat) : Prop := classID p = p

theorem round_canonical (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (p : Fin n → Nat) :
    IsCanonical (round M reps p) :=
  numbering_depends_on_equalities (round M reps p) (signature M reps p)
    (fun a b => class_eq_iff _ a b)

theorem equal_relation_equal_vector {first second : Fin n → Nat} (a : IsCanonical first)
    (b : IsCanonical second) (equal : relationOf first = relationOf second) : first = second := by
  have equivalence (i j : Fin n) : first i = first j ↔ second i = second j := by
    have ea : (i,j) ∈ relationOf first ↔ first i = first j := by simp [relationOf]
    have eb : (i,j) ∈ relationOf second ↔ second i = second j := by simp [relationOf]
    exact ea.symm.trans ((show (i,j) ∈ relationOf first ↔ (i,j) ∈ relationOf second by rw [equal]).trans eb)
  exact a.symm.trans ((numbering_depends_on_equalities _ _ equivalence).trans b)

theorem changed_vector_splits_class (M : Machine Alphabet (Fin n)) (reps : List Alphabet)
    (p : Fin n → Nat) (canonical : IsCanonical p)
    (changed : round M reps p ≠ p) :
    (relationOf (round M reps p)).card < (relationOf p).card := by
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨round_subset M reps p,fun eq => changed (equal_relation_equal_vector
      (round_canonical M reps p) canonical eq)⟩)

def AcceptanceClasses (M : Machine Alphabet (Fin n)) (p : Fin n → Nat) : Prop :=
  ∀ a b, p a = p b → M.accept a = M.accept b

def KeepsAgreement (M : Machine Alphabet (Fin n)) (p : Fin n → Nat) : Prop :=
  ∀ a b, Moore.AgreeFrom M a b → p a = p b

def initialPartition (M : Machine Alphabet (Fin n)) (q : Fin n) : Nat :=
  if M.accept q then 1 else 0

theorem initial_outputs (M : Machine Alphabet (Fin n)) : AcceptanceClasses M (initialPartition M) := by
  intro a b same
  cases x : M.accept a <;> cases y : M.accept b <;> simp_all [initialPartition]

theorem initial_agree (M : Machine Alphabet (Fin n)) : KeepsAgreement M (initialPartition M) := by
  intro a b agrees
  have result : M.accept a = M.accept b := agrees []
  simp [initialPartition,result]

theorem round_outputs {M : Machine Alphabet (Fin n)} {reps : List Alphabet} {p : Fin n → Nat}
    (known : AcceptanceClasses M p) : AcceptanceClasses M (round M reps p) :=
  fun a b same => known a b ((round_equivalence M reps p a b).mp same).1

theorem round_agree {M : Machine Alphabet (Fin n)} {reps : List Alphabet} {p : Fin n → Nat}
    (known : KeepsAgreement M p) : KeepsAgreement M (round M reps p) := by
  intro a b agrees
  exact (round_equivalence M reps p a b).mpr
    ⟨known a b agrees,fun c _ => known _ _ (Moore.agree_step M agrees c)⟩

/-- Characters outside the represented alphabet may all take the common
default target. They do not require a distinct signature column. -/
def CompleteColumns (M : Machine Alphabet (Fin n)) (reps : List Alphabet) : Prop :=
  ∀ c, (∃ r ∈ reps, ∀ q, M.step q c = M.step q r) ∨ ∀ a b, M.step a c = M.step b c

theorem stable_step {M : Machine Alphabet (Fin n)} {reps : List Alphabet} {p : Fin n → Nat}
    (columns : CompleteColumns M reps) (fixed : round M reps p = p)
    (a b : Fin n) (same : p a = p b) (c : Alphabet) :
    p (M.step a c) = p (M.step b c) := by
  have sameSignature : round M reps p a = round M reps p b := by rw [fixed,same]
  rcases columns c with ⟨r,listed,reproduce⟩ | default
  · rw [reproduce a,reproduce b]
    exact ((round_equivalence M reps p a b).mp sameSignature).2 r listed
  · rw [default a b]

theorem signature_partition_correct {M : Machine Alphabet (Fin n)} {reps : List Alphabet}
    {partition : Fin n → Nat} (columns : CompleteColumns M reps)
    (outputs : AcceptanceClasses M partition) (keeps : KeepsAgreement M partition)
    (fixed : round M reps partition = partition) (a b : Fin n) :
    partition a = partition b ↔ Moore.AgreeFrom M a b := by
  refine ⟨?_,keeps a b⟩
  intro same word
  induction word generalizing a b with
  | nil => exact outputs a b same
  | cons c rest ih => exact ih _ _ (stable_step columns fixed a b same c)

theorem stable_matches_moore [Fintype Alphabet] {M : Machine Alphabet (Fin n)}
    {reps : List Alphabet} {partition : Fin n → Nat} (columns : CompleteColumns M reps)
    (outputs : AcceptanceClasses M partition) (keeps : KeepsAgreement M partition)
    (fixed : round M reps partition = partition) (a b : Fin n) :
    partition a = partition b ↔ (a,b) ∈ Moore.relation M :=
  (signature_partition_correct columns outputs keeps fixed a b).trans (Moore.mem_relation_iff M a b).symm

structure Timing where
  deadline : Nat
  roundAt : Nat → Nat
  rowAt : Nat → Nat → Nat

inductive Stop
  | timeout
  | fuel

def timedOut (timing : Timing) (iteration count : Nat) : Bool :=
  decide (timing.deadline ≤ timing.roundAt iteration) ||
    (List.range count).any (fun row =>
      decide (row % 4096 = 0 ∧ timing.deadline ≤ timing.rowAt iteration row))

def runMoore (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (timing : Timing) :
    Nat → Nat → (Fin n → Nat) → Except Stop (Fin n → Nat)
  | 0, _, _ => .error .fuel
  | gas+1, iteration, partition =>
      if timedOut timing iteration n then .error .timeout
      else
        let next := round M reps partition
        if next = partition then .ok partition
        else runMoore M reps timing gas (iteration+1) next

theorem run_sound (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (timing : Timing)
    (fuel iteration : Nat) (prior result : Fin n → Nat)
    (outputs : AcceptanceClasses M prior) (keeps : KeepsAgreement M prior)
    (observed : runMoore M reps timing fuel iteration prior = .ok result) :
    AcceptanceClasses M result ∧ KeepsAgreement M result ∧ round M reps result = result := by
  induction fuel generalizing iteration prior with
  | zero => cases observed
  | succ gas ih =>
    rw [runMoore] at observed
    by_cases expired : timedOut timing iteration n = true
    · simp [expired] at observed
    · rw [ite_eq_right expired] at observed
      dsimp only at observed
      by_cases unchanged : round M reps prior = prior
      · rw [ite_eq_left unchanged] at observed
        obtain rfl := Except.ok.inj observed
        exact ⟨outputs,keeps,unchanged⟩
      · rw [ite_eq_right unchanged] at observed
        exact ih _ _ (round_outputs outputs) (round_agree keeps) observed

theorem run_has_fuel (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (timing : Timing)
    (fuel iteration : Nat) (prior : Fin n → Nat) (canonical : IsCanonical prior)
    (room : (relationOf prior).card < fuel)
    (time : ∀ i, timedOut timing i n = false) :
    ∃ stable, runMoore M reps timing fuel iteration prior = .ok stable := by
  induction fuel generalizing iteration prior with
  | zero => omega
  | succ gas ih =>
    by_cases unchanged : round M reps prior = prior
    · exact ⟨prior,by simp [runMoore,time,unchanged]⟩
    · have smaller := changed_vector_splits_class M reps prior canonical unchanged
      obtain ⟨done,found⟩ := ih (iteration+1) (round M reps prior) (round_canonical M reps prior)
        (by omega)
      exact ⟨done,by simpa [runMoore,time,unchanged] using found⟩

theorem sufficient_moore_rounds (M : Machine Alphabet (Fin n)) (reps : List Alphabet)
    (timing : Timing) (time : ∀ i, timedOut timing i n = false) :
    ∃ stable, runMoore M reps timing (n*n+2) 0 (initialPartition M) = .ok stable := by
  by_cases unchanged : round M reps (initialPartition M) = initialPartition M
  · exact ⟨initialPartition M,by simp [runMoore,time,unchanged]⟩
  · have count : (relationOf (round M reps (initialPartition M))).card ≤ n*n := by
      have bound := Finset.card_le_univ (relationOf (round M reps (initialPartition M)))
      simpa [Fintype.card_prod] using bound
    obtain ⟨done,found⟩ := run_has_fuel M reps timing (n*n+1) 1
      (round M reps (initialPartition M)) (round_canonical M reps _) (by omega) time
    exact ⟨done,by simpa [runMoore,time,unchanged] using found⟩

theorem dead_class_zero (key : Fin (n+1) → Key) : classID key 0 = 0 := by
  have first : firstRow key 0 = 0 := le_antisymm (first_row_le key 0 0 rfl) (Fin.zero_le _)
  simp [classID,earlierKeys,first]

def rowsInClass (p : Fin n → Nat) (id : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun row => p row = id

def representativeForClass (p : Fin n → Nat) (id : Nat) : Option (Fin n) :=
  if live : (rowsInClass p id).Nonempty then some ((rowsInClass p id).min' live) else none

theorem representative_for_present_class (p : Fin n → Nat) (row : Fin n) :
    representativeForClass p (p row) = some (firstRow p row) := by
  unfold representativeForClass
  change (if h : (matchingRows p row).Nonempty then _ else _) = _
  rw [dite_eq_left (matching_nonempty p row)]
  rfl

def numericQuotient (M : Machine Alphabet (Fin n)) (p : Fin n → Nat) : Machine Alphabet Nat where
  start := p M.start
  step id c := ((representativeForClass p id).map (fun q => p (M.step q c))).getD 0
  accept id := ((representativeForClass p id).map M.accept).getD false

def quotientHom (M : Machine Alphabet (Fin n)) (reps : List Alphabet) (p : Fin n → Nat)
    (columns : CompleteColumns M reps) (outputs : AcceptanceClasses M p)
    (fixed : round M reps p = p) : Machine.Hom M (numericQuotient M p) where
  map := p
  start := rfl
  step row c := by
    change p (M.step row c) =
      ((representativeForClass p (p row)).map (fun q => p (M.step q c))).getD 0
    rw [representative_for_present_class]
    exact (stable_step columns fixed _ _ (first_row_matches p row) c).symm
  accept row := by
    change M.accept row = ((representativeForClass p (p row)).map M.accept).getD false
    rw [representative_for_present_class]
    exact (outputs _ _ (first_row_matches p row)).symm

theorem quotient_preserves_language (M : Machine Alphabet (Fin n)) (reps : List Alphabet)
    (p : Fin n → Nat) (columns : CompleteColumns M reps) (outputs : AcceptanceClasses M p)
    (fixed : round M reps p = p) (word : List Alphabet) :
    (numericQuotient M p).accepts word = M.accepts word :=
  ((quotientHom M reps p columns outputs fixed).accepts word).symm

theorem canonical_quotient_keeps_dead_zero (M : Machine Alphabet (Fin (n+1)))
    (reps : List Alphabet) (p : Fin (n+1) → Nat) (fixed : round M reps p = p)
    (reject : M.accept 0 = false) (absorbs : ∀ c, M.step 0 c = 0) :
    p 0 = 0 ∧ representativeForClass p 0 = some 0 ∧
      (numericQuotient M p).accept 0 = false ∧ ∀ c, (numericQuotient M p).step 0 c = 0 := by
  have canonical : IsCanonical p := fixed ▸ round_canonical M reps p
  have number : p 0 = 0 := Eq.trans (congrFun canonical.symm 0) (dead_class_zero p)
  have first : firstRow p 0 = 0 :=
    le_antisymm (first_row_le p 0 0 rfl) (Fin.zero_le _)
  have selected := representative_for_present_class p 0
  rw [number,first] at selected
  exact ⟨number,selected,by simp [numericQuotient,selected,reject],
    fun c => by simp [numericQuotient,selected,absorbs,number]⟩

section ConcreteColumns

open RustDeterminize
open RustResidualAlgebra (Reg)

def edgeSet (e : Edge) : List Interval := [⟨e.range.rep.val,e.range.stop-1⟩]

def allEdgeSets (rows : Fin (n+1) → List Edge) : List (List Interval) :=
  (List.finRange (n+1)).flatMap (fun q => (rows q).map edgeSet)

def rangeMachine (rows : Fin (n+1) → List Edge) (accepting : Fin (n+1) → Bool)
    (start : Fin (n+1)) : Machine Scalar (Fin (n+1)) where
  start := start
  accept := accepting
  step q c :=
    let key := lookup (rows q) c
    if valid : key < n+1 then ⟨key,valid⟩ else 0

private theorem edge_set_hit (e : Edge) (positive : 0 < e.range.stop) (c : Scalar) :
    Reg.label (edgeSet e) c = true ↔ e.range.Hits c := by
  simp only [Reg.label,edgeSet,List.any_cons,List.any_nil,Bool.or_false,Interval.contains_iff,Cell.Hits]
  omega

private theorem same_edge_lookup (edges : List Edge) (a b : Scalar)
    (agree : ∀ e ∈ edges, e.range.Hits a ↔ e.range.Hits b) :
    lookup edges a = lookup edges b := by
  suffices same :
      edges.find? (fun e => decide (e.range.Hits a)) = edges.find? (fun e => decide (e.range.Hits b)) by
    simp only [lookup,same]
  induction edges with
  | nil => rfl
  | cons head tail ih =>
    have equal : decide (head.range.Hits a) = decide (head.range.Hits b) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact agree _ List.mem_cons_self)
    simp only [List.find?_cons,equal,ih (fun e member => agree e (List.mem_cons_of_mem _ member))]

theorem actual_range_columns (rows : Fin (n+1) → List Edge) (accepting : Fin (n+1) → Bool)
    (start : Fin (n+1)) (valid : ∀ q e, e ∈ rows q → 0 < e.range.stop) :
    CompleteColumns (rangeMachine rows accepting start) (RustDerivativeSearch.symbolic (allEdgeSets rows)) := by
  intro c
  have member (q : Fin (n+1)) (e : Edge) (listed : e ∈ rows q) : edgeSet e ∈ allEdgeSets rows :=
    List.mem_flatMap.mpr ⟨q,List.mem_finRange q,List.mem_map.mpr ⟨e,listed,rfl⟩⟩
  by_cases live : ∃ set ∈ allEdgeSets rows, Reg.label set c = true
  · obtain ⟨r,listed,_,coverage⟩ := RustDerivativeSearch.representative_sound (allEdgeSets rows) c live
    refine Or.inl ⟨r,listed,?_⟩
    intro q
    have selected := same_edge_lookup (rows q) c r (fun e found =>
      ((edge_set_hit e (valid q e found) c).symm.trans
        (Iff.of_eq (congrArg (· = true) (coverage (edgeSet e) (member q e found)).symm))).trans
        (edge_set_hit e (valid q e found) r))
    unfold rangeMachine
    dsimp only
    rw [selected]
  · have fallback (q : Fin (n+1)) :
        (rangeMachine rows accepting start).step q c = 0 := by
      have absent : (rows q).find? (fun e => decide (e.range.Hits c)) = none := by
        apply List.find?_eq_none.mpr
        intro e found hit
        exact live ⟨edgeSet e,member q e found,
          (edge_set_hit e (valid q e found) c).mpr (of_decide_eq_true hit)⟩
      simp [rangeMachine,lookup,absent]
    exact Or.inr (fun a b => (fallback a).trans (fallback b).symm)

end ConcreteColumns

end RegexRel.RustMooreRefinement
