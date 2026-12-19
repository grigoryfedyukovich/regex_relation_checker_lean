module

public import RegexRel.MatchRelD1MirLiveBackend

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model Stop)
open MatchRelD1MirIntern (bucketCallees)
open MatchSource (Samples)
open MatchRelD3MirAntimirov (Fault)
open MatchRelD2MemoWalk (PrivateMemo)

abbrev CollisionTable := List (RustResidualCache.Entry Bool Nat)

def collisionModel : Model Bool where
  step := fun _ _ => true
  accept := fun _ => false
  dead := fun _ => false
  language := fun _ => 0
  accepts := by intro k; simp
  rejects := by intro k dead; rfl
  consumes := by intro k c; simp

def collisionMemo : PrivateMemo collisionModel Nat where
  Valid := fun _ => True
  resolve := fun memo _ _ => (true,memo + 1)
  exact := by intros; exact ⟨rfl,trivial⟩

def constantSamples : Samples :=
  ⟨0,fun _ => 0,fun {_ _} _ => le_rfl,fun _ => le_rfl⟩

def collidingTrace (cap : Nat) : Except Fault (LiveResult Bool CollisionTable Nat) :=
  executeWithActualMap collisionModel .antimirov (bucketCallees fun _ => 0)
    [] (fun k => [k]) collisionMemo ⟨cap,1,64⟩ constantSamples "aaa" false 0

structure CollisionSummary where
  stop : Stop
  states : List Bool
  falseId : Option Nat
  trueId : Option Nat
  buckets : List UInt64
  charges : Nat
  polls : Nat
  memoCalls : Nat

def collisionSummary (trace : LiveResult Bool CollisionTable Nat) : CollisionSummary :=
  ⟨trace.stop,trace.live.store.states,
    (bucketCallees fun _ => 0).get trace.live.store.ids false,
    (bucketCallees fun _ => 0).get trace.live.store.ids true,
    trace.live.store.ids.map (·.bucket),trace.live.generated,trace.polls,trace.memo⟩

/-- Both distinct keys survive in the same bucket. Final transition reuse
at full cap performs three charges but only two private memo calls. -/
theorem collision_full_cap_revisit :
    (collidingTrace 2).map collisionSummary =
      .ok ⟨.decided false,[false,true],some 0,some 1,[0,0],3,3,2⟩ := by
  rfl

/-- A new colliding key is still refused when the cap is genuinely full.
The original map and vector survive and the refused attempt is charged. -/
theorem collision_full_cap_refusal :
    (collidingTrace 1).map collisionSummary =
      .ok ⟨.stateLimit,[false],some 0,none,[0],1,1,1⟩ := by
  rfl

end RegexRel.MatchRelD1MirInit
