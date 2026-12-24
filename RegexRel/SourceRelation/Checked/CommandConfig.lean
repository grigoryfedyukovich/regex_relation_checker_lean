module

public import RegexRel.SourceRelation.Checked.StartupAcquisition
public import RegexRel.SourceMatch.Budget

/-! Command startup takes typed options and a snapshot of the selected file.
The checked command entry supplies the stores and the startup switch. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open MatchRelG3CliEndpoint (Flags Options)
open MatchRelG3RawNfa (NativeConfig)
open ConfigSnapshot (Snapshot)

abbrev StartupResult := Except MatchCLI.Process (NativeConfig × ByteArray)

def startup (snapshot : Snapshot) (opts : Options) : Option StartupResult :=
  StartupAcquisition.decode snapshot opts

/-- Run the startup switch of the checked executable with the file bytes
and the diagnostic formatter decoded from the same snapshot. -/
def executableStartup (program : StartupRoute.Program lib cli) (stores : Entry.Stores)
    (snapshot : Snapshot) (opts : Options) : Option StartupResult := do
  guard (ConfigSnapshot.addresses snapshot opts.explicit)
  let files := snapshot.files
  if ConfigSnapshot.supported snapshot then
    StartupRoute.startup program.code stores opts files.service (files.format ConfigSnapshot.display)
  else
    let .file _ bytes := snapshot | none
    let detail ← TomlFailure.body bytes
    StartupRoute.startup program.code stores opts files.service (files.format (fun _ => detail))

theorem executable_startup_exact (program : StartupRoute.Program lib cli) {entry : Entry.Program}
    (loaded : Entry.decode cli = some entry) (snapshot : Snapshot) (opts : Options) :
    executableStartup program entry.stores snapshot opts = startup snapshot opts := by
  unfold executableStartup startup StartupAcquisition.decode
  simp only [StartupRoute.startup_exact program loaded]
  rfl

theorem startup_typed {snapshot : Snapshot} {opts : Options} {raw : RegexConfig.Config}
    (read : ConfigSnapshot.Raw snapshot opts.explicit raw) :
    startup snapshot opts =
      some (SourceMatch.Config.afterWrites opts.printConfig (SourceMatch.Config.writes opts.flags raw)) :=
  StartupAcquisition.typed_before_render read

theorem startup_defaults (opts : Options) (implicit : opts.explicit = none) :
    startup .defaults opts =
      some (SourceMatch.Config.afterWrites opts.printConfig
        (SourceMatch.Config.writes opts.flags RegexConfig.defaults)) :=
  startup_typed (.inl ⟨rfl, implicit, rfl⟩)

theorem startup_file (opts : Options) {text : String} {fields raw}
    (decoded : ConfigDocument.decode text = some (fields, raw)) :
    startup (.file (opts.explicit.getD ConfigReceipt.localPath) text.toUTF8) opts =
      some (SourceMatch.Config.afterWrites opts.printConfig (SourceMatch.Config.writes opts.flags raw)) :=
  startup_typed (.inr ⟨_,text,fields,rfl,rfl,decoded,ConfigDocument.no_duplicate decoded,
    ((ConfigDocument.decode_iff ..).mp decoded).2⟩)

theorem startup_missing (opts : Options) (path : String) (explicit : opts.explicit = some path) :
    startup (.missing path) opts =
      some (.error (SourceMatch.Config.inputFailure
        ("failed to read configuration " ++ path ++ ": " ++ ConfigSnapshot.missingText))) := by
  apply StartupAcquisition.decode_iff.mpr
  refine ⟨by simp [ConfigSnapshot.addresses, explicit], .inl ⟨rfl, ?_⟩⟩
  unfold SourceMatch.Config.startup SourceMatch.Config.resolved
  simp only [Startup.configInput, explicit, ConfigSnapshot.missing_load, Except.bind]
  rfl

theorem startup_invalid_utf8 (opts : Options) {bytes : ByteArray} (invalid : ¬ bytes.IsValidUTF8) :
    let path := opts.explicit.getD ConfigReceipt.localPath
    startup (.file path bytes) opts =
      some (.error ⟨2,ByteArray.empty,ConfigReceipt.invalidFrame (Snapshot.file path bytes).files path⟩) := by
  dsimp only
  let path := opts.explicit.getD ConfigReceipt.localPath
  have address : ConfigSnapshot.addresses (.file path bytes) opts.explicit = true := by
    simp [ConfigSnapshot.addresses, path]
  have supported : ConfigSnapshot.supported (.file path bytes) = true := by
    simp [ConfigSnapshot.supported, String.fromUTF8?, invalid]
  apply StartupAcquisition.decode_iff.mpr
  refine ⟨address, .inl ⟨supported, ?_⟩⟩
  have read := ConfigSnapshot.invalid_read (Bool.and_eq_true_iff.mpr ⟨address,supported⟩) invalid
  have stopped : (SourceMatch.Config.load
      (Snapshot.file (opts.explicit.getD ConfigReceipt.localPath) bytes).files.service opts.explicit).result =
      .error (.read path .invalidUtf8) :=
    congrArg SourceMatch.Config.Load.result read
  unfold SourceMatch.Config.startup SourceMatch.Config.resolved
  simp only [Startup.configInput, stopped, Except.bind]
  rfl

theorem startup_toml_error (opts : Options) {bytes : ByteArray} {detail : String}
    (diagnostic : TomlFailure.body bytes = some detail) :
    let path := opts.explicit.getD ConfigReceipt.localPath
    startup (.file path bytes) opts = some (.error ⟨2,.empty,(TomlFailure.frame path detail).toUTF8⟩) := by
  dsimp only
  let path := opts.explicit.getD ConfigReceipt.localPath
  have address : ConfigSnapshot.addresses (.file path bytes) opts.explicit = true := by
    simp [ConfigSnapshot.addresses, path]
  have unsupported : ConfigSnapshot.supported (.file path bytes) = false := by
    obtain ⟨text,rfl,undecoded⟩ := TomlFailure.body_no_decode diagnostic
    rw [← Bool.not_eq_true]
    intro supported
    obtain ⟨fields,raw,read⟩ := (ConfigSnapshot.typed_file path text).mp supported
    rw [undecoded] at read
    contradiction
  apply StartupAcquisition.decode_iff.mpr
  exact ⟨address, .inr ⟨path,bytes,detail,rfl,unsupported,diagnostic,
    (TomlFailure.startup_stops (Startup.configInput opts) diagnostic rfl).symm⟩⟩

/-- Spell the effective native configuration by setting all six overrides. -/
def configFlags (cfg : NativeConfig) : Flags :=
  ⟨some cfg.alphabet, some cfg.cap, some cfg.deadline, some cfg.repeatLimit, some cfg.dot,
    some cfg.ciExit⟩

theorem config_flags_writes (cfg : NativeConfig) (raw : RegexConfig.Config) :
    SourceMatch.Config.writes (configFlags cfg) raw = cfg.values := rfl

def canonicalOptions (cfg : NativeConfig) (rule : MatchCLI.Rule) (json stats : Bool) : Options :=
  { flags := configFlags cfg, rule := some rule, json := json, stats := stats }

theorem config_valid_of_scope {cfg : NativeConfig} {texts : List String}
    (scope : SourceMatch.Scope.Canonical cfg texts) (repeatPositive : 0 < cfg.repeatLimit.toNat)
    (exitRange : 1 ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt ≤ 255) :
    RegexConfig.ValidConfig cfg.values :=
  ⟨exitRange,scope.cap.1,repeatPositive,scope.deadline.1⟩

theorem startup_after_writes (cfg : NativeConfig) (printConfig : Bool)
    (valid : RegexConfig.ValidConfig cfg.values) :
    SourceMatch.Config.afterWrites printConfig cfg.values =
      (MatchRelG3Config.executableDisplay printConfig cfg.values).map fun header => (cfg,header) := by
  obtain ⟨exit,cap,repetition,deadline⟩ := valid
  simp only [SourceMatch.Config.afterWrites, exit, Nat.ne_of_gt cap, Nat.ne_of_gt repetition,
    Nat.ne_of_gt deadline, and_self, not_true_eq_false, ↓reduceIte, SourceMatch.Config.native_values]

theorem startup_ok_iff {snapshot : Snapshot} {opts : Options} {cfg : NativeConfig}
    {header : ByteArray} :
    startup snapshot opts = some (.ok (cfg,header)) ↔
      ∃ raw, ConfigSnapshot.Raw snapshot opts.explicit raw ∧
        cfg.values = SourceMatch.Config.writes opts.flags raw ∧
        RegexConfig.ValidConfig cfg.values ∧
        MatchRelG3Config.executableDisplay opts.printConfig cfg.values = .ok header := by
  constructor
  · exact StartupAcquisition.accepted_stores
  · rintro ⟨raw, read, written, valid, displayed⟩
    rw [startup_typed read, ← written, startup_after_writes cfg opts.printConfig valid, displayed]
    rfl

theorem startup_canonical (cfg : NativeConfig) (rule : MatchCLI.Rule) (json stats : Bool)
    {snapshot : Snapshot} {raw : RegexConfig.Config}
    (loaded : ConfigSnapshot.Raw snapshot none raw) (valid : RegexConfig.ValidConfig cfg.values) :
    startup snapshot (canonicalOptions cfg rule json stats) = some (.ok (cfg, ByteArray.empty)) := by
  apply startup_ok_iff.mpr
  exact ⟨raw,loaded,(config_flags_writes cfg raw).symm,valid,rfl⟩

theorem startup_defaults_canonical (cfg : NativeConfig) (rule : MatchCLI.Rule) (json stats : Bool)
    (valid : RegexConfig.ValidConfig cfg.values) :
    startup .defaults (canonicalOptions cfg rule json stats) = some (.ok (cfg, ByteArray.empty)) :=
  startup_canonical cfg rule json stats (.inl ⟨rfl,rfl,rfl⟩) valid

end RegexRel.SourceRelation.Checked.Command42
