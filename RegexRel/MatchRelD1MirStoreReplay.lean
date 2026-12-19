module

public import RegexRel.MatchRelD1MirInitRefine

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open MatchRelD1MirIntern (Store Callees Laws Rep Control project pinnedControl)
open RustResidualMatch (intern)

def Worker.internControl : Worker → Control
  | .brzozowski => MatchRelD1MirInternCaptured.derivative
  | .antimirov => MatchRelD1MirInternCaptured.antimirov

theorem Worker.intern_control_exact (worker : Worker) : worker.internControl = pinnedControl := by
  cases worker <;> rfl

def modelAttempt {K : Type} [DecidableEq K] (states : List K) (key : K) (cap : Nat) :
    Option Nat × List K :=
  match intern states key cap with
  | none => (none,states)
  | some (id,updated) => (some id,updated)

theorem refusal_retains_store {K M : Type} (worker : Worker) (ops : Callees K M)
    (store : Store K M) (key : K) (cap : Nat)
    (refused : (worker.internControl.run ops store key cap).1 = none) :
    (worker.internControl.run ops store key cap).2 = store := by
  rw [Worker.intern_control_exact] at refused ⊢
  cases found : ops.get store.ids key with
  | some id => simp [Control.run,pinnedControl,found] at refused
  | none =>
    by_cases full : cap ≤ store.states.length
    · simp [Control.run,pinnedControl,found,full]
    · simp [Control.run,pinnedControl,found,full] at refused

theorem step_preserves_actual_map {K M : Type} [DecidableEq K] (worker : Worker)
    (ops : Callees K M) (laws : Laws ops) (store : Store K M) (rep : Rep ops store)
    (key : K) (cap : Nat) :
    let out := worker.internControl.run ops store key cap
    (out.1,out.2.states) = modelAttempt store.states key cap ∧ Rep ops out.2 := by
  let out := worker.internControl.run ops store key cap
  have correct : project out = intern store.states key cap ∧ Rep ops out.2 := by
    simpa only [out,Worker.intern_control_exact] using
      MatchRelD1MirIntern.pinned_intern_exact ops laws store rep key cap
  refine ⟨?_,correct.2⟩
  cases choice : out.1 with
  | none =>
    have same := refusal_retains_store worker ops store key cap choice
    have modelNone : intern store.states key cap = none := by
      simpa only [project,choice,Option.map_none] using correct.1.symm
    rw [modelAttempt,modelNone,same]
  | some id =>
    have modelSome : intern store.states key cap = some (id,out.2.states) := by
      simpa only [project,choice,Option.map_some] using correct.1.symm
    rw [modelAttempt,modelSome]

/-- Carry the actual map through an entire sequence of captured interner
calls. Requests may be revisits, admitted fresh keys or refusals. -/
def replayStore {K M : Type} (worker : Worker) (ops : Callees K M) :
    List (K × Nat) → Store K M → List (Option Nat) × Store K M
  | [], store => ([],store)
  | (key,cap) :: rest, store =>
    let actual := worker.internControl.run ops store key cap
    let further := replayStore worker ops rest actual.2
    (actual.1 :: further.1,further.2)

def modelStore {K : Type} [DecidableEq K] :
    List (K × Nat) → List K → List (Option Nat) × List K
  | [], states => ([],states)
  | (key,cap) :: rest, states =>
    let logical := modelAttempt states key cap
    let further := modelStore rest logical.2
    (logical.1 :: further.1,further.2)

theorem actual_store_replay_exact {K M : Type} [DecidableEq K] (worker : Worker)
    (ops : Callees K M) (laws : Laws ops) (requests : List (K × Nat))
    (store : Store K M) (rep : Rep ops store) :
    let result := replayStore worker ops requests store
    (result.1,result.2.states) = modelStore requests store.states ∧ Rep ops result.2 := by
  induction requests generalizing store with
  | nil => exact ⟨rfl,rep⟩
  | cons request rest ih =>
    obtain ⟨key,cap⟩ := request
    let actual := worker.internControl.run ops store key cap
    let engine := modelAttempt store.states key cap
    have projected := step_preserves_actual_map worker ops laws store rep key cap
    have restExact := ih actual.2 projected.2
    have choices : actual.1 = engine.1 := congrArg Prod.fst projected.1
    have states : actual.2.states = engine.2 := congrArg Prod.snd projected.1
    refine ⟨?_,restExact.2⟩
    change (actual.1 :: (replayStore worker ops rest actual.2).1,
      (replayStore worker ops rest actual.2).2.states) =
      (engine.1 :: (modelStore rest engine.2).1,(modelStore rest engine.2).2)
    rw [choices, ← states, ← restExact.1]

/-- The new map allocation and every later probe share the same store.
No reconstruction from the vector or collision-free hash is needed. -/
theorem initialized_store_replay_exact {K M : Type} [DecidableEq K] (worker : Worker)
    (calls : Callees K M) (laws : Laws calls)
    (fresh : M) (absent : ∀ key, calls.get fresh key = none)
    (singleton : K → List K) (single : ∀ key, singleton key = [key])
    (start : K) (requests : List (K × Nat)) :
    let out := replayStore worker calls requests (newStore capturedInit worker calls fresh singleton start)
    (out.1,out.2.states) = modelStore requests [start] ∧ Rep calls out.2 := by
  have initial := captured_initialize_rep worker calls laws fresh absent singleton single start
  have exactRun := actual_store_replay_exact worker calls laws requests _ initial.2
  simpa only [initial.1] using exactRun

end RegexRel.MatchRelD1MirInit
