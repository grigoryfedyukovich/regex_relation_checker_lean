module

public import RegexRel.MatchRelD1MirLiveWalk

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model Edge lookup keyAt)
open MatchRelD1MirIntern (Store Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Fault)

abbrev EdgeKey := Nat × Scalar

/-- Both timed implementations use the pair of the present state id
and current Rust char for lookup and successful insertion. -/
def EdgeRep (ops : Callees EdgeKey T) (table : T) (edges : List Edge) : Prop :=
  ∀ source letter, ops.get table (source,letter) = lookup source letter edges

theorem edge_empty (ops : Callees EdgeKey T) (table : T)
    (fresh : ∀ key, ops.get table key = none) : EdgeRep ops table [] :=
  fun source letter => fresh (source,letter)

theorem edge_insert (ops : Callees EdgeKey T) (laws : Laws ops) (table : T) (edges : List Edge)
    (valid : EdgeRep ops table edges) (source : Nat) (letter : Scalar) (target : Nat) :
    EdgeRep ops (ops.insert table (source,letter) target) (⟨source,letter,target⟩ :: edges) := by
  intro src ch
  rw [laws.inserted,lookup,List.findSome?_cons]
  by_cases same : (src,ch) = (source,letter)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    simp
  · have reverse : ¬ (source = src ∧ letter = ch) :=
      fun h => same (Prod.ext h.1.symm h.2.symm)
    simp only [same,ite_false,reverse]
    exact valid src ch

structure TwoMaps (K M T : Type) where
  store : Store K M
  current : Nat
  outer : T
  generated : Nat

/-- The edge list is proof data supplied only by the simulation. -/
def TwoMaps.project (state : TwoMaps K M T) (edges : List Edge) : Live K M :=
  ⟨state.store,state.current,edges,state.generated⟩

structure TwoMove (K M T Memo : Type) where
  installed : Bool
  after : TwoMaps K M T
  memo : Memo

def TwoMove.project (move : TwoMove K M T Memo) (edges : List Edge) : Move K M Memo :=
  ⟨move.installed,move.after.project edges,move.memo⟩

/-- The cache lookup precedes every computation on the private memo.
Only successful admission inserts the captured tuple in the outer map. -/
def advanceTwoMaps {m : Model K} (worker : Worker) (inner : Callees K M)
    (outer : Callees EdgeKey T) (resolve : PrivateMemo m Memo) (cap : Nat)
    (state : TwoMaps K M T) (c : Scalar) (memo : Memo) : Except Fault (TwoMove K M T Memo) :=
  match outer.get state.outer (state.current,c) with
  | some id => .ok ⟨true,{state with current := id},memo⟩
  | none =>
    match state.store.states[state.current]? with
    | none => .error .absentState
    | some key =>
      let (next,memo') := resolve.resolve memo key c
      let (target,store') := worker.internControl.run inner state.store next cap
      match target with
      | none => .ok ⟨false,{state with store := store'},memo'⟩
      | some id => .ok ⟨true,⟨store',id,outer.insert state.outer (state.current,c) id,state.generated⟩,memo'⟩

theorem outer_hit_skips_memo_and_intern {m : Model K} (worker : Worker) (inner : Callees K M)
    (outer : Callees EdgeKey T) (resolve : PrivateMemo m Memo) (cap : Nat) (state : TwoMaps K M T)
    (c : Scalar) (memo : Memo) (id : Nat) (hit : outer.get state.outer (state.current,c) = some id) :
    advanceTwoMaps worker inner outer resolve cap state c memo =
      .ok ⟨true,{state with current := id},memo⟩ := by
  simp only [advanceTwoMaps,hit]

theorem refused_outer_miss_keeps_both_maps {m : Model K} (worker : Worker) (inner : Callees K M)
    (outer : Callees EdgeKey T) (resolve : PrivateMemo m Memo) (cap : Nat) (state : TwoMaps K M T)
    (c : Scalar) (memo memo' : Memo) (key next : K)
    (miss : outer.get state.outer (state.current,c) = none)
    (known : state.store.states[state.current]? = some key)
    (resolved : resolve.resolve memo key c = (next,memo'))
    (refused : (worker.internControl.run inner state.store next cap).1 = none) :
    advanceTwoMaps worker inner outer resolve cap state c memo = .ok ⟨false,state,memo'⟩ := by
  simp only [advanceTwoMaps,miss,known,resolved]
  rw [refused,refusal_retains_store worker inner state.store next cap refused]

/-- Lookup faults, refusals, hits and successful misses simulate precisely
the same step. Project only the observable image of the outer map. -/
theorem advance_two_maps_exact {m : Model K} (worker : Worker) (inner : Callees K M)
    (outer : Callees EdgeKey T) (laws : Laws outer) (resolve : PrivateMemo m Memo) (cap : Nat)
    (state : TwoMaps K M T) (edges : List Edge) (c : Scalar) (memo : Memo)
    (valid : EdgeRep outer state.outer edges) :
    match advanceTwoMaps worker inner outer resolve cap state c memo with
    | .error fault => advanceLive worker inner resolve cap (state.project edges) c memo = .error fault
    | .ok move => ∃ next, EdgeRep outer move.after.outer next ∧
        advanceLive worker inner resolve cap (state.project edges) c memo = .ok (move.project next) := by
  rw [advanceTwoMaps,valid]
  unfold advanceLive
  simp only [TwoMaps.project,keyAt,Live.model]
  cases hit : lookup state.current c edges with
  | some id => exact ⟨edges,valid,rfl⟩
  | none =>
    cases known : state.store.states[state.current]? with
    | none => rfl
    | some key =>
      cases computed : resolve.resolve memo key c with
      | mk candidate memo' =>
        simp only [computed]
        cases target : (worker.internControl.run inner state.store candidate cap).1 with
        | none => exact ⟨edges,valid,rfl⟩
        | some id => exact ⟨_,edge_insert outer laws state.outer edges valid state.current c id,rfl⟩

theorem scalar_word_fits (c : Scalar) : c.val < 2^32 := by
  have range := c.property.1
  omega

end RegexRel.MatchRelD1MirInit
