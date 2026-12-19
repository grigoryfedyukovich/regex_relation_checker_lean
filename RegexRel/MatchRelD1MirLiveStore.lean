module

public import RegexRel.MatchRelD1MirStoreReplay

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open MatchRelD1MirIntern (Store Callees Laws Rep Control project pinnedControl)
open RustResidualMatch (State Model Edge keyAt lookup intern)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Fault attempt)

structure Live (K M : Type) where
  store : Store K M
  current : Nat
  cache : List Edge
  generated : Nat

def Live.model (state : Live K M) : State K :=
  ⟨state.store.states,state.current,state.cache,state.generated⟩

structure Move (K M Memo : Type) where
  installed : Bool
  after : Live K M
  memo : Memo

def Move.model (out : Move K M Memo) : Option (State K) × Memo :=
  (if out.installed then some out.after.model else none,out.memo)

/-- Use the carried physical map and vector for the captured interner
call. A transition-table hit never calls the inner memo or the interner. -/
def advanceLive {K M Memo : Type} {m : Model K} (worker : Worker) (ops : Callees K M)
    (resolve : PrivateMemo m Memo) (cap : Nat) (state : Live K M) (c : Scalar) (memo : Memo) :
    Except Fault (Move K M Memo) :=
  match lookup state.current c state.cache with
  | some id => .ok ⟨true,{state with current := id},memo⟩
  | none =>
    match keyAt state.model state.current with
    | none => .error .absentState
    | some key =>
      let (next,memo') := resolve.resolve memo key c
      let (target,store') := worker.internControl.run ops state.store next cap
      match target with
      | none => .ok ⟨false,{state with store := store'},memo'⟩
      | some id => .ok ⟨true,
        {state with store := store', current := id, cache := ⟨state.current,c,id⟩ :: state.cache},memo'⟩

theorem physical_hit_skips_inner {K M Memo : Type} {m : Model K} (worker : Worker)
    (ops : Callees K M) (resolve : PrivateMemo m Memo) (cap : Nat) (state : Live K M)
    (c : Scalar) (memo : Memo) (id : Nat) (found : lookup state.current c state.cache = some id) :
    advanceLive worker ops resolve cap state c memo = .ok ⟨true,{state with current := id},memo⟩ := by
  simp only [advanceLive,found]

theorem captured_inner_projection {K M : Type} [DecidableEq K] (worker : Worker)
    (ops : Callees K M) (laws : Laws ops) (store : Store K M) (rep : Rep ops store)
    (next : K) (cap : Nat) :
    let out := worker.internControl.run ops store next cap
    project out = MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.antimirov store.states next cap ∧
      Rep ops out.2 := by
  rw [MatchRelD1MirIntern.runInterner_exact _ MatchRelD1MirInternCaptured.antimirov_control,
    Worker.intern_control_exact]
  exact MatchRelD1MirIntern.pinned_intern_exact ops laws store rep next cap

/-- Each carried update has the same projected effect as the checked
worker operation. A refusal keeps the actual map and vector unchanged. -/
theorem advance_live_exact {K M Memo : Type} [DecidableEq K] {m : Model K} (worker : Worker)
    (ops : Callees K M) (laws : Laws ops) (resolve : PrivateMemo m Memo) (cap : Nat)
    (state : Live K M) (c : Scalar) (memo : Memo) (rep : Rep ops state.store) :
    let out := advanceLive worker ops resolve cap state c memo
    out.map Move.model = attempt resolve cap state.model c memo ∧
      ∀ move, out = .ok move → Rep ops move.after.store ∧
        (move.installed = false → move.after = state) := by
  dsimp only
  have current : state.model.current = state.current := rfl
  have cache : state.model.cache = state.cache := rfl
  cases found : lookup state.current c state.cache with
  | some id =>
    rw [physical_hit_skips_inner worker ops resolve cap state c memo id found,
      MatchRelD3MirAntimirov.attempt_hit_skips_private_cache resolve cap state.model memo c id (by rw [current,cache]; exact found)]
    refine ⟨rfl,?_⟩
    intro move ran
    have same := Except.ok.inj ran
    subst move
    exact ⟨rep,by simp⟩
  | none =>
    cases known : keyAt state.model state.current with
    | none =>
      simp [advanceLive,attempt,current,cache,found,known,Except.map]
    | some key =>
      cases computed : resolve.resolve memo key c with
      | mk candidate memo' =>
        let physical := worker.internControl.run ops state.store candidate cap
        have exactStore : project physical = MatchRelD1MirIntern.runInterner
            MatchRelD1MirInternCaptured.antimirov state.store.states candidate cap ∧ Rep ops physical.2 :=
          captured_inner_projection worker ops laws state.store rep candidate cap
        cases admitted : physical.1 with
        | none =>
          have projected : MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.antimirov
              state.store.states candidate cap = none := by
            simpa only [project,admitted,Option.map_none] using exactStore.1.symm
          have unchanged : physical.2 = state.store :=
            refusal_retains_store worker ops state.store candidate cap admitted
          have physicalResult :
              advanceLive worker ops resolve cap state c memo =
                .ok ⟨false,{state with store := physical.2},memo'⟩ := by
            simp only [advanceLive,found,known,computed]
            change (match physical.1 with | none => _ | some _ => _) = _
            rw [admitted]
          rw [physicalResult]
          refine ⟨?_,?_⟩
          · simp only [attempt,current,cache,found,known,computed]
            rw [show state.model.states = state.store.states from rfl,projected]
            rfl
          · intro move isMove
            have same := Except.ok.inj isMove
            subst move
            exact ⟨exactStore.2,fun _ => congrArg (fun stored => {state with store := stored}) unchanged⟩
        | some id =>
          have projected : MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.antimirov
              state.store.states candidate cap = some (id,physical.2.states) := by
            simpa only [project,admitted,Option.map_some] using exactStore.1.symm
          let updated := {state with
            store := physical.2
            current := id
            cache := ⟨state.current,c,id⟩ :: state.cache}
          have physicalResult :
              advanceLive worker ops resolve cap state c memo = .ok ⟨true,updated,memo'⟩ := by
            simp only [advanceLive,found,known,computed]
            change (match physical.1 with | none => _ | some _ => _) = _
            rw [admitted]
          rw [physicalResult]
          refine ⟨?_,?_⟩
          · simp only [attempt,current,cache,found,known,computed]
            rw [show state.model.states = state.store.states from rfl,projected]
            rfl
          · intro move isMove
            have same := Except.ok.inj isMove
            subst move
            exact ⟨exactStore.2,by simp⟩

end RegexRel.MatchRelD1MirInit
