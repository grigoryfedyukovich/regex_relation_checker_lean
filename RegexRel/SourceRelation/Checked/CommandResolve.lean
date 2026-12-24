module

public import RegexRel.SourceRelation.Checked.Command42

/-! File settings, partial overrides and canonical command spellings.
Resolving the same effective config gives the same process on both routes,
including a rejected config and an abort on the header. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Options defaultRule defaultSelection)
open ConfigSnapshot (Snapshot)
open BuilderDispatch (Memory)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {pin : Canonical.Capture} {cfg : NativeConfig}

variable {s : Settings} {x : Request} {snap : Snapshot} {raw : RegexConfig.Config}

def modeOf (s : Settings) : Mode :=
  ⟨s.options.rule.getD defaultRule,s.options.json,s.options.stats,s.options.printConfig⟩

theorem launch_settings (c : Certificate pin) (svc : Expansion.Services) (snap : Snapshot)
    (native : Argv.Native (spell s x)) (selected : s.options.selection = defaultSelection) :
    launch c svc snap (spell s x) = (startup snap s.options).map fun start =>
      start.map fun p => (fields s x,p) := by
  have accepts : readArgs svc (spell s x) = some (fields s x) := by
    simp [readArgs,(Entry.native_iff _).mpr native,spell_no_probe,spell_rewrite,spell_recognized,
      fields,selected,guard]
  unfold launch
  rw [accepts]
  simp only [Option.bind_eq_bind, executable_startup_exact c.startup c.relation.command.trace.loaded]
  change (startup snap s.options).bind _ = _
  cases startup snap s.options <;> rfl

def afterStartup (c : Certificate pin) (m : Memory) (host : Host) (o : Mode)
    (x : Request) : StartupResult → Option Result
  | .error p => some (startupError host.io p)
  | .ok (cfg,h) => do
    let header := if o.printConfig then some h else none
    if interrupted host.io header then return headerAbort host.io header
    let (a,d) ← analyze c m host cfg x
    return finish host.io header o.json a d (frame cfg (settings cfg o).options d)

private theorem frame_settings (cfg : NativeConfig) (s : Settings) (d : Draft) :
    frame cfg s.options d = frame cfg (settings cfg (modeOf s)).options d := by
  cases d <;> rfl

theorem runAt_settings (c : Certificate pin) (m : Memory) (host : Host) (snap : Snapshot)
    (native : Argv.Native (spell s x)) (selected : s.options.selection = defaultSelection) :
    runAt c m host snap (spell s x) =
      (startup snap s.options).bind (afterStartup c m host (modeOf s) x) := by
  unfold runAt
  rw [launch_settings c host.expansion snap native selected]
  cases startup snap s.options with
  | none => rfl
  | some start =>
    cases start with
    | error => rfl
    | ok p =>
      obtain ⟨cfg,h⟩ := p
      simp only [Option.map_some,Except.map,fields,Option.bind_eq_bind,Option.bind,afterStartup]
      cases ran : analyze c m host cfg x with
      | none => rfl
      | some pair =>
        obtain ⟨a,d⟩ := pair
        simp only [runFrame_exact,frame_settings cfg s d]
        rfl

/-- A decoded file followed by any subset of the flags is observationally
equal to spelling the six resulting values in an empty working directory.
This equation does not assume validation or allocation success. -/
theorem effective_command (c : Certificate pin) (m : Memory) (host : Host)
    (native : Argv.Native (spell s x)) (selected : s.options.selection = defaultSelection)
    (read : ConfigSnapshot.Raw snap s.options.explicit raw)
    (effective : cfg.values = SourceMatch.Config.writes s.options.flags raw)
    (spelled : Argv.Native (spell (settings cfg (modeOf s)) x)) :
    runAt c m host snap (spell s x) = run c m host (spell (settings cfg (modeOf s)) x) := by
  unfold run
  rw [runAt_settings c m host snap native selected,runAt_settings c m host .defaults spelled rfl,
    startup_typed read,← effective,startup_defaults _ rfl]
  rfl

theorem file_rejected (c : Certificate pin) (m : Memory) (host : Host)
    (native : Argv.Native (spell s x)) (selected : s.options.selection = defaultSelection)
    {p : MatchCLI.Process} (failed : startup snap s.options = some (.error p)) :
    runAt c m host snap (spell s x) = some (startupError host.io p) ∧
      (startupError host.io p).decision = none ∧
      Published host.io none ⟨p.err,false,p.code⟩ false (startupError host.io p).delivery := by
  refine ⟨?_,by unfold Result.decision; split <;> rfl,published host.io none ⟨p.err,false,p.code⟩ false⟩
  rw [runAt_settings c m host snap native selected,failed]
  rfl

def invalidReason (v : RegexConfig.Config) : String :=
  if ¬ (1 ≤ v.ciExitCode ∧ v.ciExitCode ≤ 255) then "ci_exit_code must be between 1 and 255"
  else if v.maxProductStates = 0 then "max_product_states must be greater than zero"
  else if v.maxRepeat = 0 then "max_repeat must be greater than zero"
  else "timeout_ms must be greater than zero"

theorem invalid_config (c : Certificate pin) (m : Memory) (host : Host)
    (native : Argv.Native (spell s x)) (selected : s.options.selection = defaultSelection)
    (read : ConfigSnapshot.Raw snap s.options.explicit raw)
    (invalid : ¬ RegexConfig.ValidConfig (SourceMatch.Config.writes s.options.flags raw)) :
    let v := SourceMatch.Config.writes s.options.flags raw
    let p := SourceMatch.Config.inputFailure (invalidReason v)
    runAt c m host snap (spell s x) = some (startupError host.io p) ∧
      (startupError host.io p).decision = none ∧
      Published host.io none ⟨p.err,false,2⟩ false (startupError host.io p).delivery := by
  apply file_rejected c m host native selected
  rw [startup_typed read]
  generalize SourceMatch.Config.writes s.options.flags raw = v at *
  simp only [SourceMatch.Config.afterWrites, invalidReason]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  exfalso
  apply invalid
  unfold RegexConfig.ValidConfig
  omega

end RegexRel.SourceRelation.Checked.Command42
