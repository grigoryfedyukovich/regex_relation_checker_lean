module

public import RegexRel.MatchRelD3MirAntimirovRefine
public import RegexRel.MatchRelM3Coverage

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

open MatchRelM3Coverage (exactSamples lateSamples observations)
open MatchOrient (emit)
open RustResidualMatch (Model seed)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock)

def probeModel : Model Bool where
  step := fun _ _ => true
  accept := fun _ => false
  dead := id
  language := fun _ => 0
  accepts := by intro key; simp
  rejects := by intro key dead; rfl
  consumes := by intro key scalar; simp

def probeMemo : MatchRelD2MemoWalk.PrivateMemo probeModel Nat where
  Valid := fun _ => True
  resolve := fun n _ _ => (true,n + 1)
  exact := by intros; exact ⟨rfl,trivial⟩

/-- A two-key model isolates the captured branches from the independent
normalizer. The real Antimirov specialization is covered by the worker theorem. -/
def probe (image : Image) (input : String) (cfg : Config) (samples : Samples) :
    Except Fault MatchReport.RawResult :=
  (walkImage probeModel probeMemo image cfg samples (sourceWord input) (seed false) 0 0).map
    fun result => packRaw image input (clock samples result.polls) result.report

def probeConfig : Config := ⟨2,1,2 ^ 64 - 1⟩

/-- Changing the comparison to strict is the operand change decoded from
the separately recompiled source mutation. At exact equality, it admits
the scalar that the pinned worker refuses. -/
theorem source_deadline_mutation_changes_worker :
    probe captured "雪" probeConfig lateSamples =
      .ok (emit "雪" .timeout 1 0 2) ∧
    probe {captured with inclusive := false} "雪" probeConfig
      lateSamples = .ok (emit "雪" .exhausted 2 1 2) := by
  exact ⟨rfl,rfl⟩

theorem mutation_changes_deadline_precedence :
    probe captured "a" {probeConfig with cap := 1} lateSamples =
      .ok (emit "a" .timeout 1 0 2) ∧
    probe {captured with timeoutWhen := false} "a"
      {probeConfig with cap := 1} lateSamples = .ok (emit "a" .limit 1 1 2) := by
  exact ⟨rfl,rfl⟩

theorem mutation_changes_dead_successor_stop :
    probe captured "ba" probeConfig (observations 0 2000000) =
      .ok (emit "ba" .exhausted 2 1 2) ∧
    probe {captured with deadWhen := false} "ba" probeConfig
      (observations 0 2000000) = .ok (emit "ba" .timeout 2 1 4) := by
  exact ⟨rfl,rfl⟩

theorem mutation_changes_nullable_and_fields :
    probe captured "" probeConfig lateSamples =
      .ok (emit "" .exhausted 1 0 1) ∧
    probe {captured with nullableWhen := false} "" probeConfig
      lateSamples = .ok (emit "" .found 1 0 1) ∧
    probe {captured with timeoutCode := .unsupported} "a" probeConfig
      lateSamples = .ok (emit "a" .unsupported 1 0 2) ∧
    probe {captured with timeoutExtract := 1} "a" probeConfig
      lateSamples = .ok {emit "a" .timeout 1 0 2 with extraction := 1} := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem raw_zero_cap_and_counter_assert :
    probe captured "" {probeConfig with cap := 0} lateSamples =
      .ok (emit "" .exhausted 1 0 1) ∧
    probe captured "a" {probeConfig with cap := 0} exactSamples =
      .ok (emit "a" .limit 1 1 1) ∧
    probe captured "a" {probeConfig with wordMax := 0} exactSamples =
      .error .arithmeticOverflow := by
  exact ⟨rfl,rfl,rfl⟩


/-- The real worker specialization also reaches the arithmetic assert
after the changed deadline branch, whereas the pinned branch times out
without any charge. The zero-width environment is a negative control. -/
theorem source_mutation_exposes_real_worker_assert :
    worker captured (fun _ => 0) (MatchRelM3Coverage.literal .unicode) "雪"
      {probeConfig with wordMax := 0} lateSamples = .ok (emit "雪" .timeout 1 0 2) ∧
    worker {captured with inclusive := false} (fun _ => 0) (MatchRelM3Coverage.literal .unicode) "雪"
      {probeConfig with wordMax := 0} lateSamples = .error .arithmeticOverflow :=
  ⟨rfl,rfl⟩

end RegexRel.MatchRelD3MirAntimirov
