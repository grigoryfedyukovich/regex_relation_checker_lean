module

public import RegexRel.SourceRelation.Checked.CommandPin
public import RegexRel.SourceRelation.Checked.CommandArgs
public import RegexRel.SourceRelation.Checked.CommandDelivery

/-! The public spelling uses the forward automata route. All six config
overrides are explicit. A local file still has to load before those writes. -/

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

structure Mode where
  rule : MatchCLI.Rule := .never
  json : Bool := false
  stats : Bool := false
  printConfig : Bool := false

def settings (cfg : NativeConfig) (o : Mode) : Settings :=
  ⟨{ canonicalOptions cfg o.rule o.json o.stats with printConfig := o.printConfig }, by simp [canonicalOptions]⟩

structure Host where
  clock : Relation42.Time := ⟨#[]⟩
  limits : Match42.Site → Nat := fun _ => 2^64-1
  bytes : Nat := 2^64-1
  io : Writes := ⟨fun _ => .delivered, Emit.good⟩
  expansion : Expansion.Services := ⟨fun _ => .rejected,fun _ => false⟩

def readArgs (svc : Expansion.Services) (argv : List String) : Option Fields := do
  guard (Entry.native argv)
  guard (Expansion.probe svc argv).isNone
  let f ← recognize (Argv.rewrite argv)
  guard (f.options.selection = defaultSelection)
  return f

variable {o : Mode} {x : Request}

theorem readArgs_spell (svc : Expansion.Services)
    (native : Argv.Native (spell (settings cfg o) x)) :
    readArgs svc (spell (settings cfg o) x) = some (fields (settings cfg o) x) := by
  have selected : (fields (settings cfg o) x).options.selection = defaultSelection := rfl
  simp [readArgs, (Entry.native_iff _).mpr native, spell_no_probe, spell_rewrite, spell_recognized,
    selected, guard]

abbrev Launch := Except MatchCLI.Process (Fields × NativeConfig × ByteArray)

def launch (c : Certificate pin) (svc : Expansion.Services) (snap : Snapshot)
    (argv : List String) : Option Launch := do
  let f ← readArgs svc argv
  let start ← executableStartup c.startup c.relation.command.trace.entry.stores snap f.options
  return start.map fun p => (f,p)

theorem launch_spell (c : Certificate pin) (svc : Expansion.Services) (snap : Snapshot)
    (native : Argv.Native (spell (settings cfg o) x)) :
    launch c svc snap (spell (settings cfg o) x) =
      (startup snap (settings cfg o).options).map fun start =>
        start.map fun p => (fields (settings cfg o) x,p) := by
  unfold launch
  rw [readArgs_spell svc native]
  simp only [Option.bind_eq_bind, executable_startup_exact c.startup c.relation.command.trace.loaded]
  change (startup snap (settings cfg o).options).bind _ = _
  cases startup snap (settings cfg o).options <;> rfl

structure CommandScope (cfg : NativeConfig) (o : Mode) (x : Request) : Prop where
  canonical : Scope.Canonical cfg x.texts
  native : Argv.Native (spell (settings cfg o) x)
  repeatPositive : 0 < cfg.repeatLimit.toNat
  exitRange : 1 ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt ≤ 255
  printable : o.printConfig = true → MatchConfig.Printable cfg.values

def headerFor (cfg : NativeConfig) (o : Mode) : Option ByteArray :=
  if o.printConfig then some (MatchCLI.utf (MatchConfig.header cfg.values)) else none

theorem launch_config (c : Certificate pin) (svc : Expansion.Services)
    {snap : Snapshot} {raw : RegexConfig.Config} (read : ConfigSnapshot.Raw snap none raw)
    (scope : CommandScope cfg o x) :
    launch c svc snap (spell (settings cfg o) x) =
      some (.ok (fields (settings cfg o) x,cfg,(headerFor cfg o).getD .empty)) := by
  rw [launch_spell c svc snap scope.native]
  have valid := config_valid_of_scope scope.canonical scope.repeatPositive scope.exitRange
  have display : MatchRelG3Config.executableDisplay (settings cfg o).options.printConfig cfg.values =
      .ok ((headerFor cfg o).getD .empty) := by
    change MatchRelG3Config.executableDisplay o.printConfig _ = _
    cases h : o.printConfig
    · simp [MatchRelG3Config.executableDisplay, h, headerFor]
    · simp [MatchRelG3Config.executableDisplay, h, headerFor, scope.printable h]
  rw [startup_ok_iff.mpr ⟨raw,read,(config_flags_writes cfg raw).symm,valid,display⟩]
  rfl

end RegexRel.SourceRelation.Checked.Command42
