module

public import RegexRel.RustAntichainEquivalence
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace RegexRel.RustAntichainOverlap

open RustAntichainInclusion
open RustNfaArena RustPreparedNfa
open RustSearchOrder (Shortlex)

variable {σ τ : Type} [LinearOrder σ] [LinearOrder τ]

def pairs (xs : Finset σ) (ys : Finset τ) : Finset (σ ×ₗ τ) :=
  (xs.product ys).map toLex.toEmbedding

omit [LinearOrder σ] [LinearOrder τ] in
@[simp] theorem mem_pairs {xs : Finset σ} {ys : Finset τ} {p : σ ×ₗ τ} :
    p ∈ pairs xs ys ↔ (ofLex p).1 ∈ xs ∧ (ofLex p).2 ∈ ys := by
  change toLex (ofLex p) ∈ pairs xs ys ↔ _
  rw [pairs,Finset.mem_map_equiv]
  exact Finset.mem_product

def enumeratedPairs (xs : List σ) (ys : List τ) : List (σ ×ₗ τ) :=
  xs.flatMap (fun x => ys.map (fun y => toLex (x,y)))

private theorem enumerated_sorted (xs : List σ) (ys : List τ)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (enumeratedPairs xs ys).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hx
      simp only [enumeratedPairs,List.flatMap_cons,List.pairwise_append,List.pairwise_map]
      refine ⟨hy.imp (fun {a b} (h : a < b) =>
        (Prod.Lex.toLex_lt_toLex (x := (x,a)) (y := (x,b))).mpr (Or.inr ⟨rfl,h⟩)),ih tail,?_⟩
      intro p hp q hq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨x',hx',rest⟩ := List.mem_flatMap.mp hq
      obtain ⟨y',_,rfl⟩ := List.mem_map.mp rest
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (head x' hx'))

theorem sorted_pairs (xs : Finset σ) (ys : Finset τ) :
    (pairs xs ys).sort (· ≤ ·) = enumeratedPairs (xs.sort (· ≤ ·)) (ys.sort (· ≤ ·)) := by
  apply (Finset.sortedLT_sort _).eq_of_mem_iff
    (enumerated_sorted _ _ (Finset.sortedLT_sort xs).pairwise (Finset.sortedLT_sort ys).pairwise).sortedLT
  intro p
  simp only [Finset.mem_sort,mem_pairs,enumeratedPairs,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨(ofLex p).1,hx,(ofLex p).2,hy,by cases p; rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨hx,hy⟩

/-- One state records one specific pair of epsilon-closed NFA paths. -/
def product (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : FinNFA Scalar (σ ×ₗ τ) where
  start := pairs A.start B.start
  step p c := pairs (A.step (ofLex p).1 c) (B.step (ofLex p).2 c)
  accept p := A.accept (ofLex p).1 && B.accept (ofLex p).2

def emptySide : FinNFA Scalar Unit where
  start := ∅
  step _ _ := ∅
  accept _ := false

@[simp] theorem emptySide_acceptSet (s : Finset Unit) : emptySide.acceptSet s = false := by
  simp [FinNFA.acceptSet,emptySide]

@[simp] theorem emptySide_post (s : Finset Unit) (c : Scalar) : emptySide.post s c = ∅ := by
  ext q
  simp [FinNFA.post,emptySide]

@[simp] theorem emptySide_rejects (w : List Scalar) : emptySide.toMachine.accepts w = false :=
  emptySide_acceptSet _

omit [LinearOrder σ] [LinearOrder τ] in
theorem pair_paths (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (p : σ ×ₗ τ) (w : List Scalar) :
    (product A B).AcceptsFrom p w ↔
      A.AcceptsFrom (ofLex p).1 w ∧ B.AcceptsFrom (ofLex p).2 w := by
  induction w generalizing p with
  | nil => simp [FinNFA.AcceptsFrom,product]
  | cons c w ih =>
    constructor
    · rintro ⟨q,hq,tail⟩
      obtain ⟨stepA,stepB⟩ := mem_pairs.mp hq
      obtain ⟨tailA,tailB⟩ := (ih q).mp tail
      exact ⟨⟨_,stepA,tailA⟩,⟨_,stepB,tailB⟩⟩
    · rintro ⟨⟨q,hq,tailA⟩,⟨r,hr,tailB⟩⟩
      exact ⟨toLex (q,r),mem_pairs.mpr ⟨hq,hr⟩,(ih _).mpr ⟨tailA,tailB⟩⟩

def Overlap (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (w : List Scalar) : Prop :=
  A.toMachine.accepts w = true ∧ B.toMachine.accepts w = true

theorem overlap_iff (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) (w : List Scalar) :
    disagree (product A B) emptySide w ↔ Overlap A B w := by
  simp only [disagree,emptySide_rejects,and_true,Overlap,FinNFA.subset_accepts_spec]
  constructor
  · rintro ⟨p,hp,tail⟩
    obtain ⟨left,right⟩ := mem_pairs.mp hp
    obtain ⟨leftTail,rightTail⟩ := (pair_paths A B p w).mp tail
    exact ⟨⟨_,left,leftTail⟩,⟨_,right,rightTail⟩⟩
  · rintro ⟨⟨q,hq,leftTail⟩,⟨r,hr,rightTail⟩⟩
    exact ⟨toLex (q,r),mem_pairs.mpr ⟨hq,hr⟩,(pair_paths A B _ w).mpr ⟨leftTail,rightTail⟩⟩

theorem product_partition {ra rb : RustNfaArena.Resources} {a b : RustNfaArena.Nfa}
    (awf : RustNfaArena.NfaWF ra a) (bwf : RustNfaArena.NfaWF rb b) :
    Partition (product (preparedMachine a) (preparedMachine b)) emptySide
      (RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)) := by
  let labels := sourceLabels a ++ sourceLabels b
  obtain ⟨sorted,_⟩ := source_partitions awf bwf
  refine ⟨sorted,?_⟩
  intro p c q both
  obtain ⟨ha,_⟩ := mem_pairs.mp both
  have first := (deltaOf_correct awf c (ofLex p).1 (ofLex q).1).mp ha
  rw [εNFA.mem_εClosure_iff_exists] at first
  obtain ⟨target,direct,path⟩ := first
  obtain ⟨edge,he,_,interval⟩ :=
    (interpret_edge_iff awf (ofLex p).1 target (some c)).mp direct
  have live : ∃ l ∈ labels, RustResidualAlgebra.Reg.label l c = true :=
    ⟨edge.label.val,List.mem_append_left _ (edge_in_labels a (ofLex p).1 edge he),
      (label_hit c _).mpr interval⟩
  obtain ⟨r,hr,le,uniform⟩ := RustDerivativeSearch.representative_sound labels c live
  refine ⟨r,hr,le,?_,fun _ => by simp⟩
  change pairs ((preparedMachine a).step _ r) ((preparedMachine b).step _ r) =
    pairs ((preparedMachine a).step _ c) ((preparedMachine b).step _ c)
  rw [prepared_step_uniform awf r c (fun l hl => uniform l (List.mem_append_left _ hl)),
      prepared_step_uniform bwf r c (fun l hl => uniform l (List.mem_append_right _ hl))]

/-- The product transition enumerates the actual nested loops for each parent
and representative, with the left target as the outer state coordinate. -/
theorem candidate_rows (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (g : Group (σ ×ₗ τ) Unit) (c : Scalar) :
    candidates (product A B) emptySide g c = g.lefts.flatMap (fun row =>
      (enumeratedPairs ((A.step (ofLex row.2).1 c).sort (· ≤ ·))
        ((B.step (ofLex row.2).2 c).sort (· ≤ ·))).map (extend emptySide g c row)) := by
  simp [candidates,product,sorted_pairs]

def check (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (cap fuel : Nat) (clock : LayerClock) : Stop :=
  run (product A B) emptySide reps cap clock fuel

def Sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ) : Stop → Prop
  | .found w => Overlap A B w ∧ ∀ v, Overlap A B v → Shortlex w v
  | .exhausted => ∀ w, ¬ Overlap A B w
  | _ => True

theorem check_sound (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    (reps : List Scalar) (part : Partition (product A B) emptySide reps)
    (cap fuel : Nat) (clock : LayerClock) :
    Sound A B (check A B reps cap fuel clock) := by
  have sound := grouped_driver_sound (product A B) emptySide reps part cap clock fuel
  change StopSound _ _ (check A B reps cap fuel clock) at sound
  cases outcome : check A B reps cap fuel clock with
  | found w =>
      rw [outcome] at sound
      exact ⟨(overlap_iff A B w).mp sound.1,fun v hv => sound.2 v ((overlap_iff A B v).mpr hv)⟩
  | exhausted =>
      rw [outcome] at sound
      exact fun v hv => sound v ((overlap_iff A B v).mpr hv)
  | timeout | stateLimit | fuelLimit => trivial

/-- The second component is always empty. In this instance the chain is a
plain seen set, with each visited product state occurring once in the arena. -/
def Seen {κ : Type} [DecidableEq κ] (s : ScanState κ Unit) : Prop :=
  (s.arena.map Node.left).Nodup ∧
    s.chain = (s.arena.map Node.left).toFinset.image (fun q => (q,∅))

theorem seen_covered {κ : Type} [DecidableEq κ] {s : ScanState κ Unit} (seen : Seen s)
    (q : κ) : Antichain.Covered s.chain q ∅ ↔ q ∈ s.arena.map Node.left := by
  rw [seen.2]
  constructor
  · rintro ⟨p,hp,same,_⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact same ▸ List.mem_toFinset.mp hr
  · intro hr
    exact ⟨(q,∅),Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr hr,rfl⟩,rfl,Finset.Subset.refl _⟩

theorem seen_append {κ : Type} [DecidableEq κ] (s : ScanState κ Unit) (n : Node κ Unit)
    (seen : Seen s) (right : n.right = ∅) (fresh : ¬ Antichain.Covered s.chain n.left n.right) :
    Seen ⟨s.arena ++ [n],Antichain.insertMinimal s.chain n.left n.right⟩ := by
  have absent : n.left ∉ s.arena.map Node.left := fun h =>
    fresh (right.symm ▸ (seen_covered seen n.left).mpr h)
  refine ⟨?_,?_⟩
  · simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append,List.nodup_singleton]
    exact ⟨seen.1,trivial,fun q hq r hr same =>
      absent ((List.mem_singleton.mp hr) ▸ (same ▸ hq))⟩
  · change Antichain.insertMinimal s.chain n.left n.right = _
    have keep : s.chain.filter (fun p => p.1 ≠ n.left ∨ ¬ n.right ⊆ p.2) = s.chain := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      refine Or.inl ?_
      intro eq
      rw [seen.2] at hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact absent (eq ▸ List.mem_toFinset.mp hq)
    rw [Antichain.insertMinimal,ite_eq_right fresh,keep,seen.2,right]
    simp

theorem seed_seen {κ : Type} [LinearOrder κ] (P : FinNFA Scalar κ) :
    Seen (initialState P emptySide) := by
  have roots : ((initialArena P emptySide).map Node.left) = P.start.sort (· ≤ ·) := by
    simp [initialArena,List.map_map,Function.comp_def]
  refine ⟨?_,?_⟩
  · change ((initialArena P emptySide).map Node.left).Nodup
    rw [roots]
    exact Finset.sort_nodup _ _
  change (initialArena P emptySide).toFinset.image _ =
    ((initialArena P emptySide).map Node.left).toFinset.image _
  rw [roots,Finset.sort_toFinset]
  ext pair
  constructor
  · intro hp
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact Finset.mem_image.mpr ⟨q,(Finset.mem_sort _).mp hq,rfl⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨⟨q,∅,[],none⟩,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨q,(Finset.mem_sort _).mpr hq,rfl⟩),rfl⟩

theorem arena_bound {κ : Type} [DecidableEq κ] [Fintype κ]
    (s : ScanState κ Unit) (seen : Seen s) : s.arena.length ≤ Fintype.card κ := by
  have h := Finset.card_le_univ (s.arena.map Node.left).toFinset
  rwa [List.toFinset_card_of_nodup seen.1,List.length_map] at h

theorem candidates_empty_right {κ : Type} [LinearOrder κ] (P : FinNFA Scalar κ)
    (reps : List Scalar) (groups : List (Group κ Unit)) :
    ∀ n ∈ layerCandidates P emptySide reps groups, n.right = ∅ := by
  intro n hn
  obtain ⟨g,_,gm⟩ := List.mem_flatMap.mp hn
  obtain ⟨c,_,hit⟩ := List.mem_flatMap.mp gm
  obtain ⟨row,_,q,_,rfl⟩ := (candidate_shape P emptySide g c n).mp hit
  exact emptySide_post _ _

theorem scan_room {κ : Type} [LinearOrder κ] [Fintype κ] (P : FinNFA Scalar κ) (cap : Nat)
    (enough : Fintype.card κ ≤ cap) (ev : List (Node κ Unit)) (empty : ∀ n ∈ ev, n.right = ∅)
    (s : ScanState κ Unit) (seen : Seen s) :
    match scan P emptySide cap ev s with
    | .found _ _ => True
    | .limit _ _ => False
    | .complete after => Seen after ∧ ∃ suffix, after.arena = s.arena ++ suffix := by
  induction ev generalizing s with
  | nil => exact ⟨seen,⟨[],by simp⟩⟩
  | cons n ns ih =>
      have tail (m) (h : m ∈ ns) := empty m (List.mem_cons_of_mem _ h)
      simp only [scan,decideAdmission]
      by_cases yes : danger P emptySide n = true
      · rw [ite_eq_left yes]; trivial
      · rw [ite_eq_right yes]
        by_cases known : Antichain.Covered s.chain n.left n.right
        · rw [ite_eq_left known]
          exact ih tail s seen
        · rw [ite_eq_right known]
          let next : ScanState κ Unit := ⟨s.arena ++ [n],Antichain.insertMinimal s.chain n.left n.right⟩
          have exactNext := seen_append s n seen (empty n List.mem_cons_self) known
          have bound := arena_bound next exactNext
          simp only [next,List.length_append,List.length_cons,List.length_nil] at bound
          rw [ite_eq_right (show ¬ cap ≤ s.arena.length by omega)]
          have more := ih tail next exactNext
          change (match scan P emptySide cap ns next with
            | .found _ _ => True
            | .limit _ _ => False
            | .complete after => Seen after ∧ ∃ suffix, after.arena = s.arena ++ suffix)
          cases result : scan P emptySide cap ns next with
          | found => trivial
          | limit => rw [result] at more; exact more
          | complete after =>
              rw [result] at more
              obtain ⟨paid,suffix,shape⟩ := more
              exact ⟨paid,n :: suffix,by
                rw [shape]
                exact List.append_assoc s.arena [n] suffix⟩

def Definitive : Stop → Prop
  | .found _ | .exhausted => True
  | _ => False

def Nonexpiring (clock : LayerClock) : Prop :=
  (∀ d, clock.beforeLayer d < clock.deadline) ∧
  (∀ d i, clock.beforeGroup d i < clock.deadline)

theorem clockedGroups_all {κ : Type} (clock : LayerClock) (live : Nonexpiring clock)
    (d : Nat) (groups : List (Group κ Unit)) : clockedGroups clock d groups = groups := by
  unfold clockedGroups
  have all (ps : List (Group κ Unit × Nat)) :
      ps.takeWhile (fun p => decide (clock.beforeGroup d p.2 < clock.deadline)) = ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [List.takeWhile,live.2 d p.2,ih]
  rw [all,List.zipIdx_map_fst]

private theorem frontier_more {κ : Type} [LinearOrder κ] (P : FinNFA Scalar κ)
    (reps : List Scalar) (depth : Nat) (state after : ScanState κ Unit) (groups : List (Group κ Unit))
    (old : LayerReady P emptySide reps depth state groups)
    (next : LayerReady P emptySide reps (depth+1) after
      (regroup emptySide after.arena (layerCandidates P emptySide reps groups)))
    (nonempty : regroup emptySide after.arena (layerCandidates P emptySide reps groups) ≠ [])
    (extended : ∃ suffix, after.arena = state.arena ++ suffix) :
    state.arena.length < after.arena.length := by
  obtain ⟨suffix,shape⟩ := extended
  by_contra! small
  have same : after.arena = state.arena := by
    have noSuffix : suffix = [] := List.length_eq_zero_iff.mp (by
      rw [shape,List.length_append] at small
      omega)
    simp [shape,noSuffix]
  generalize groupEq : regroup emptySide after.arena (layerCandidates P emptySide reps groups) = gs
  cases gs with
  | nil => exact nonempty groupEq
  | cons g gs =>
    have member : g ∈ regroup emptySide after.arena (layerCandidates P emptySide reps groups) :=
      groupEq ▸ List.mem_cons_self
    have nonzero := (List.mem_filter.mp member).2
    cases rows : g.lefts with
    | nil => simp [rows] at nonzero
    | cons row rs =>
        obtain ⟨n,indexed,_,word,_,_⟩ := next.groupSoundness g member row (rows ▸ List.mem_cons_self)
        have oldNode : n ∈ state.arena := same ▸ List.mem_of_getElem? indexed
        have oldDepth := old.depthBound n oldNode
        rw [word,next.groupDepth g member] at oldDepth
        omega

theorem layers_definitive {κ : Type} [LinearOrder κ] [Fintype κ]
    (P : FinNFA Scalar κ) (reps : List Scalar) (part : Partition P emptySide reps)
    (cap : Nat) (room : Fintype.card κ ≤ cap) (clock : LayerClock) (live : Nonexpiring clock)
    (fuel depth : Nat) (state : ScanState κ Unit) (groups : List (Group κ Unit))
    (ready : LayerReady P emptySide reps depth state groups)
    (seen : Seen state) (gasEnough : Fintype.card κ < fuel + state.arena.length) :
    Definitive (runLayers P emptySide reps cap clock fuel depth state groups) := by
  induction fuel generalizing depth state groups with
  | zero =>
      have bound := arena_bound state seen
      omega
  | succ gas ih =>
      rw [runLayers]
      by_cases empty : groups.isEmpty = true
      · rw [ite_eq_left empty]; trivial
      · rw [ite_eq_right empty,ite_eq_right (Nat.not_le.mpr (live.1 depth)),
          clockedGroups_all clock live depth groups]
        dsimp only
        let ev := layerCandidates P emptySide reps groups
        have space := scan_room P cap room (layerCandidates P emptySide reps groups)
          (candidates_empty_right P reps groups) state seen
        cases result : scan P emptySide cap (layerCandidates P emptySide reps groups) state with
        | found => trivial
        | limit => rw [result] at space; exact space
        | complete after =>
            rw [result] at space
            dsimp only
            rw [ite_eq_left (rfl : groups.length = groups.length)]
            let next := regroup emptySide after.arena ev
            change Definitive (runLayers P emptySide reps cap clock gas (depth+1) after next)
            by_cases done : next.isEmpty = true
            · cases gas <;> rw [runLayers,ite_eq_left done] <;> trivial
            · have advance := complete_layer_ready P emptySide cap reps part depth state groups ready after result
              have more := frontier_more P reps depth state after groups ready advance
                (fun nil => done (List.isEmpty_iff.mpr (show next = [] from nil))) space.2
              exact ih _ _ _ advance space.1 (by omega)

theorem run_definitive {κ : Type} [LinearOrder κ] [Fintype κ]
    (P : FinNFA Scalar κ) (reps : List Scalar) (part : Partition P emptySide reps)
    (cap fuel : Nat) (clock : LayerClock) (room : Fintype.card κ ≤ cap)
    (gasEnough : Fintype.card κ < fuel) (live : Nonexpiring clock) :
    Definitive (run P emptySide reps cap clock fuel) := by
  unfold run
  by_cases hit : (P.acceptSet P.start && !emptySide.acceptSet emptySide.start) = true
  · rw [ite_eq_left hit]; trivial
  · rw [ite_eq_right hit]
    have seen := seed_seen P
    have bound := arena_bound _ seen
    rw [ite_eq_right (show ¬cap < (initialArena P emptySide).length by
      intro h
      exact Nat.not_lt_of_ge (bound.trans room) h)]
    have no : ¬ disagree P emptySide [] := by
      intro h
      change P.acceptSet P.start = true ∧ emptySide.acceptSet emptySide.start = false at h
      exact hit (by simp [h.1,h.2])
    exact layers_definitive P reps part cap room clock live fuel 0 _ _
      (initial_layer_ready P emptySide reps no) seen (by omega)

theorem pair_search_contract (A : FinNFA Scalar σ) (B : FinNFA Scalar τ)
    [Fintype (σ ×ₗ τ)] (reps : List Scalar) (part : Partition (product A B) emptySide reps)
    (cap fuel : Nat) (clock : LayerClock) :
    Sound A B (check A B reps cap fuel clock) ∧
      (Fintype.card (σ ×ₗ τ) ≤ cap → Fintype.card (σ ×ₗ τ) < fuel →
        Nonexpiring clock → Definitive (check A B reps cap fuel clock)) :=
  ⟨check_sound A B reps part cap fuel clock,run_definitive _ reps part cap fuel clock⟩

theorem prepared_pair_search_contract {ra rb : Resources} {a b : Nfa}
    (awf : NfaWF ra a) (bwf : NfaWF rb b) (cap fuel : Nat) (clock : LayerClock) :
    let out := check (preparedMachine a) (preparedMachine b)
      (RustDerivativeSearch.symbolic (sourceLabels a ++ sourceLabels b)) cap fuel clock
    Sound (preparedMachine a) (preparedMachine b) out ∧
      (a.states.length * b.states.length ≤ cap → a.states.length * b.states.length < fuel →
        Nonexpiring clock → Definitive out) := by
  let inst : Fintype (Fin a.states.length ×ₗ Fin b.states.length) := Fintype.ofEquiv _ toLex
  have count : Fintype.card (Fin a.states.length ×ₗ Fin b.states.length) =
      a.states.length * b.states.length := by
    rw [← Fintype.card_congr (toLex : Fin a.states.length × Fin b.states.length ≃ _)]
    simp
  simpa only [count] using
    pair_search_contract _ _ _ (product_partition awf bwf) cap fuel clock

end RegexRel.RustAntichainOverlap
