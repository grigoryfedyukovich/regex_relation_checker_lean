module

public import RegexRel.MatchRelD1MirInitCaptured
public import RegexRel.MatchRelD2MirCaptured
public import RegexRel.MatchRelD3MirAntimirovWalk

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open MatchRelD1MirIntern (Store Callees Laws Rep pinnedControl pinned_hit_unchanged functionalCallees)
open RustResidualMatch (seed findState keyAt State Good Model Report)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm)
open MatchRelD1MirConstruct (kindTag)
open MatchRelD2MirRegLeaves (captured_nullable_exact)

theorem captured_initialize_rep {K M : Type} [DecidableEq K] (worker : Worker)
    (calls : Callees K M) (laws : Laws calls)
    (fresh : M) (absent : ∀ key, calls.get fresh key = none)
    (singleton : K → List K) (single : ∀ key, singleton key = [key]) (start : K) :
    let out := newStore capturedInit worker calls fresh singleton start
    out.states = [start] ∧ Rep calls out := by
  have fields := initialized_fields capturedInit worker calls laws fresh absent singleton single start
  refine ⟨fields.1,?_⟩
  intro query
  rw [fields.2,fields.1]
  cases worker <;> simp [findState,Image.id,capturedInit,eq_comm]

def standardStore {K : Type} [DecidableEq K] (worker : Worker) (start : K) :
    Store K (K → Option Nat) :=
  newStore capturedInit worker functionalCallees (fun _ => none) (fun key => [key]) start

theorem standard_store_states {K : Type} [DecidableEq K] (worker : Worker) (start : K) :
    (standardStore worker start).states = [start] := rfl

theorem standard_store_rep {K : Type} [DecidableEq K] (worker : Worker) (start : K) :
    Rep functionalCallees (standardStore worker start) :=
  (captured_initialize_rep worker functionalCallees MatchRelD1MirIntern.functionalLaws
    (fun _ => none) (fun _ => rfl) (fun key => [key]) (fun _ => rfl) start).2

/-- Initial allocation is already complete at cap zero. Revisiting the
seed through the decoded interner remains a hit at any cap. -/
theorem seed_hit_any_cap {K : Type} [DecidableEq K] (worker : Worker) (start : K) (cap : Nat) :
    pinnedControl.run functionalCallees (standardStore worker start) start cap =
      (some 0,standardStore worker start) := by
  apply pinned_hit_unchanged _ _ (standard_store_rep worker start)
  simp [standard_store_states,findState]

theorem captured_linear_seed (r : Reg) :
    initLinear capturedInit r = RustLinearForm.canonical [r] := by
  cases r <;> simp [initLinear,capturedInit,kindTag,RustLinearForm.canonical]

theorem captured_linear_nullable (form : List Reg) :
    linearNullable capturedInit form = form.any RustResidualFrontier.nullable := by
  unfold linearNullable
  rw [show capturedInit.requireAll = false from rfl]
  simp only [Bool.false_eq_true,ite_false]
  exact congrArg (List.any form) (funext captured_nullable_exact)

def antimirovInitial (r : Reg) (normal : r.Normal) : NormalForm :=
  ⟨initLinear capturedInit r,by
    rw [captured_linear_seed]
    exact (initialForm r normal).property⟩

theorem antimirov_initial_exact (r : Reg) (normal : r.Normal) :
    antimirovInitial r normal = initialForm r normal :=
  Subtype.ext (captured_linear_seed r)

theorem captured_linear_final_tests (form : NormalForm) :
    linearNullable capturedInit form.val = RustResidualMatch.antimirov.accept form ∧
      linearDead form.val = RustResidualMatch.antimirov.dead form :=
  ⟨captured_linear_nullable form.val,rfl⟩

def brzInitial (r : Reg) : State Reg :=
  ⟨(standardStore .brzozowski r).states,MatchRelD2MirCaptured.captured.initialId,
    [],MatchRelD2MirCaptured.captured.initialGenerated⟩

def antiInitial (r : Reg) (normal : r.Normal) : State NormalForm :=
  ⟨(standardStore .antimirov (antimirovInitial r normal)).states,
    MatchRelD3MirAntimirov.captured.initialId,[],MatchRelD3MirAntimirov.captured.initialGenerated⟩

theorem brzozowski_worker_initial_exact (r : Reg) : brzInitial r = seed r := rfl

theorem antimirov_worker_initial_exact (r : Reg) (normal : r.Normal) :
    antiInitial r normal = seed (initialForm r normal) := by
  change seed (antimirovInitial r normal) = _
  rw [antimirov_initial_exact]

/-- The empty-subject path runs the final test on the initialized key,
with zero polls and zero charge, regardless of cap or elapsed samples. -/
theorem initial_empty_antimirov {Memo : Type} (ops : MatchRelD2MemoWalk.PrivateMemo
    RustResidualMatch.antimirov Memo) (memo : Memo) (r : Reg) (normal : r.Normal)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : MatchSource.Samples) :
    MatchRelD3MirAntimirov.walkImage RustResidualMatch.antimirov ops MatchRelD3MirAntimirov.captured
      cfg samples [] (antiInitial r normal) memo 0 =
      .ok ⟨⟨.decided (linearNullable capturedInit (antimirovInitial r normal).val),antiInitial r normal⟩,memo,0⟩ := by
  have initial : antiInitial r normal = seed (antimirovInitial r normal) := rfl
  rw [initial]
  simp only [MatchRelD3MirAntimirov.walkImage, MatchRelD3MirAntimirov.done,
    show keyAt (seed (antimirovInitial r normal)) 0 = some (antimirovInitial r normal) from rfl,
    show (seed (antimirovInitial r normal)).current = 0 from rfl,
    show MatchRelD3MirAntimirov.captured.nullableWhen = true from rfl,beq_true]
  rw [(captured_linear_final_tests _).1]

/-- Even a structurally dead seed reaches the first poll on a nonempty
subject. When that poll meets a zero deadline, no charge occurs. -/
theorem initial_dead_antimirov_polls {Memo : Type} (ops : MatchRelD2MemoWalk.PrivateMemo
    RustResidualMatch.antimirov Memo) (memo : Memo) (c : Scalar) (cs : List Scalar)
    (cap width : Nat) (samples : MatchSource.Samples) :
    linearDead (antimirovInitial .null .null).val = true ∧
      MatchRelD3MirAntimirov.walkImage RustResidualMatch.antimirov ops MatchRelD3MirAntimirov.captured
        ⟨cap,0,width⟩ samples (c :: cs) (antiInitial .null .null) memo 0 =
        .ok ⟨⟨.timeout,antiInitial .null .null⟩,memo,1⟩ := by
  refine ⟨rfl,?_⟩
  rw [MatchRelD3MirAntimirov.walkImage,MatchRelD3MirAntimirov.captured_poll_expired]
  simp only [Nat.zero_le,decide_true,ite_true]

theorem initial_dead_brzozowski_polls {Memo : Type} (ops : MatchRelD2MemoWalk.PrivateMemo
    RustResidualMatch.brzozowski Memo) (memo : Memo) (c : Scalar) (cs : List Scalar)
    (cap : Nat) (nanos : Nat → Nat) :
    MatchRelD2MirCaptured.captured.walk ops MatchRelD2MirWorker.projectedStorage cap 0 nanos
      (c :: cs) (brzInitial .null) memo 0 =
      some ⟨⟨.timeout,brzInitial .null⟩,memo,1⟩ := by
  have late := (MatchRelD2MirWorker.standard_poll 0 (nanos 0)).mpr (Nat.zero_le _)
  simp only [MatchRelD2MirWorker.Plan.walk,MatchRelD2MirCaptured.captured_exact_operands,late,ite_true]

theorem initial_operand_mutations :
    let mutated := newStore {capturedInit with brzozowskiId := 1} .brzozowski
      MatchRelD1MirIntern.functionalCallees (fun (_ : Nat) => none) (fun key => [key]) 7
    mutated.ids 7 = some 1 ∧ ¬Rep MatchRelD1MirIntern.functionalCallees mutated ∧
      linearNullable capturedInit [] = false ∧
      linearNullable {capturedInit with requireAll := true} [] = true := by
  dsimp only
  refine ⟨rfl,?_,rfl,rfl⟩
  intro impossible
  have mismatch := impossible 7
  change some 1 = some 0 at mismatch
  cases mismatch

end RegexRel.MatchRelD1MirInit
