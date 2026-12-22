module

public import RegexRel.SourceRelation.Checked.TomlFailure
public import RegexRel.SourceMatch.ConfigDiagnostics

/-! A single checked interface resolves supported snapshots or publishes the
recognized TOML diagnostic. Both outcomes use the same selected path,
command-level stores and display wrapper. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StartupAcquisition

open SourceMatch
open ConfigSnapshot (Snapshot)
open MatchRelG3CliEndpoint (Options)
open MatchRelG3RawNfa (NativeConfig)

def decode (x : Snapshot) (o : Options) :
    Option (Except MatchCLI.Process (NativeConfig × ByteArray)) := do
  guard (ConfigSnapshot.addresses x o.explicit)
  let f := x.files
  let input := Startup.configInput o
  if ConfigSnapshot.supported x then
    return Config.startup input f.service (f.format ConfigSnapshot.display)
  else
    let .file _ bytes := x | none
    let detail ← TomlFailure.body bytes
    return Config.startup input f.service (f.format (fun _ => detail))

variable {x : Snapshot} {o : Options} {result : Except MatchCLI.Process (NativeConfig × ByteArray)}

theorem decode_iff :
    decode x o = some result ↔
      ConfigSnapshot.addresses x o.explicit = true ∧
      ((ConfigSnapshot.supported x = true ∧ result =
        Config.startup (Startup.configInput o) x.files.service
          (x.files.format ConfigSnapshot.display)) ∨
      ∃ path bytes detail, x = .file path bytes ∧ ConfigSnapshot.supported x = false ∧
        TomlFailure.body bytes = some detail ∧ result =
          Config.startup (Startup.configInput o) x.files.service
            (x.files.format (fun _ => detail))) := by
  unfold decode
  by_cases address : ConfigSnapshot.addresses x o.explicit = true
  · simp only [address,guard, ↓reduceIte,Bind.bind,pure,Option.bind_some,true_and]
    by_cases supported : ConfigSnapshot.supported x = true
    · simp [supported,eq_comm]
    · simp only [supported,Bool.false_eq_true,↓reduceIte,false_and,false_or]
      cases x with
      | defaults => exact False.elim (supported rfl)
      | missing path => exact False.elim (supported rfl)
      | file path bytes =>
        rw [Option.bind_eq_some_iff]
        constructor
        · rintro ⟨detail,found,same⟩
          exact ⟨path,bytes,detail,rfl,True.intro,found,
            (Option.some.inj same).symm⟩
        · rintro ⟨other,data,detail,same,_,found,rfl⟩
          obtain ⟨rfl,rfl⟩ := Snapshot.file.inj same
          exact ⟨detail,found,rfl⟩
  · simp [address,guard]

theorem document_before_overrides {path : String} {bytes : ByteArray}
    {detail : String} (h : decode (.file path bytes) o = some result)
    (failed : TomlFailure.body bytes = some detail) :
    path = o.explicit.getD ConfigReceipt.localPath ∧
    Config.load (Snapshot.file path bytes).files.service o.explicit =
      ⟨ConfigSnapshot.probeCalls o.explicit ++ [.read path,.parse],
        .error (.parse path (.document ()))⟩ ∧
    result = .error ⟨2,.empty,(TomlFailure.frame path detail).toUTF8⟩ := by
  obtain ⟨addr, branch⟩ := decode_iff.mp h
  have pathEq : path = o.explicit.getD ConfigReceipt.localPath := by
    simpa [ConfigSnapshot.addresses] using addr
  refine ⟨pathEq,TomlFailure.load_stops failed pathEq,?_⟩
  rcases branch with ⟨supported, _⟩ | ⟨q, bs, msg, same, _, recognized, eq⟩
  · obtain ⟨text,rfl,bad⟩ := TomlFailure.body_no_decode failed
    obtain ⟨fields,cfg,decoded⟩ := (ConfigSnapshot.typed_file path text).mp supported
    rw [bad] at decoded
    contradiction
  · obtain ⟨rfl,rfl⟩ := Snapshot.file.inj same
    obtain rfl := Option.some.inj (recognized.symm.trans failed)
    rw [eq]
    exact TomlFailure.startup_stops (Startup.configInput o) failed pathEq

/-- A successfully loaded typed document reaches the validation chain
on the stored values, before the optional configuration renderer. -/
theorem typed_before_render {raw : RegexConfig.Config}
    (loaded : ConfigSnapshot.Raw x o.explicit raw) :
    decode x o = some (Config.afterWrites o.printConfig (Config.writes o.flags raw)) := by
  obtain ⟨gate,read⟩ := (ConfigSnapshot.load_iff ..).mpr loaded
  obtain ⟨addr,supported⟩ := Bool.and_eq_true_iff.mp gate
  refine decode_iff.mpr ⟨addr,.inl ⟨supported,?_⟩⟩
  exact (Config.validation_order (Startup.configInput o) x.files.service
    (x.files.format ConfigSnapshot.display) read).symm

/-- The admitted byte-level branch supplies the ordinary source startup
with the same formatter that was selected by the checker. -/
theorem executable (p : StartupRoute.Program lib cli) {entry : Entry.Program}
    (loaded : Entry.decode cli = some entry) (h : decode x o = some result) :
    ∃ display : MatchRelG3ConfigFile.ParseFailure Unit → String,
      StartupRoute.startup p.code entry.stores o x.files.service (x.files.format display) =
        some result := by
  obtain ⟨_, ⟨_,run⟩ | ⟨_,_,detail,_,_,_,run⟩⟩ := decode_iff.mp h
  · exact ⟨_, (StartupRoute.startup_exact p loaded ..).trans (congrArg some run.symm)⟩
  · exact ⟨fun _ => detail,
      (StartupRoute.startup_exact p loaded ..).trans (congrArg some run.symm)⟩

theorem accepted_stores {cfg : NativeConfig} {header : ByteArray}
    (h : decode x o = some (.ok (cfg,header))) :
    ∃ raw, ConfigSnapshot.Raw x o.explicit raw ∧
      cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig cfg.values ∧
      MatchRelG3Config.executableDisplay o.printConfig cfg.values = .ok header := by
  obtain ⟨addr,branch⟩ := decode_iff.mp h
  rcases branch with ⟨supported, run⟩ | ⟨p, bytes, d, rfl, _, bad, _⟩
  · have gate : ConfigSnapshot.allowed x o.explicit = true := by
      simp [ConfigSnapshot.allowed,addr,supported]
    obtain ⟨resolved,displayed⟩ := (Config.startup_ok ..).mp run.symm
    obtain ⟨raw,origin,written,valid⟩ :=
      (ConfigSnapshot.resolve_iff (Startup.configInput o) x cfg.values).mp ⟨gate,resolved⟩
    exact ⟨raw,origin,written,valid,displayed⟩
  · obtain ⟨_,_,impossible⟩ := document_before_overrides h bad
    contradiction

end RegexRel.SourceRelation.Checked.StartupAcquisition
