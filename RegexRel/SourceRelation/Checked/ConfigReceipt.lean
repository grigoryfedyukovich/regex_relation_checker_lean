module

public import Batteries.Data.Except
public import RegexRel.SourceRelation.Checked.ExpandedReceipt
public import RegexRel.SourceRelation.Checked.StartupEvidence

/-! A configuration receipt names the branch of load_config and carries
the selected read before UTF-8 decoding. The same decoded text feeds both
the checked configuration visitor and the external TOML document service. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ConfigReceipt

open SourceMatch RelationEvidence
open MatchRelG3CliEndpoint (Options Format)
open MatchRelG3ConfigFile (Entries Services ParseFailure)
open DiagnosticRoute (ReadError BinaryReads text)

structure Files (I S : Type) where
  probe : String → Bool
  raw : BinaryReads I
  entries : String → Except S Entries
  displayPath : String → String

def Files.service (f : Files I S) : Services (ReadError I) S :=
  ⟨f.probe,fun path => text (f.raw.readBytes path),f.entries,f.displayPath⟩

def Files.format (f : Files I S) (displayToml : ParseFailure S → String) : Format (ReadError I) S :=
  ⟨fun
    | .io e => f.raw.display e
    | .invalidUtf8 => DiagnosticRoute.invalidMessage,displayToml⟩

inductive Origin (I : Type) where
  | defaults
  | local (raw : Except I ByteArray)
  | explicit (path : String) (raw : Except I ByteArray)
  deriving DecidableEq

def localPath : String := "regexrel.toml"

def origin (f : Files I S) (explicit : Option String) : Origin I :=
  match explicit with
  | some path => .explicit path (f.raw.readBytes path)
  | none =>
    if f.probe localPath then .local (f.raw.readBytes localPath) else .defaults

def calls : Origin I → List Config.FileCall
  | .defaults => [.probe localPath,.defaults]
  | .local _ => [.probe localPath,.read localPath]
  | .explicit path _ => [.read path]

/-- The trace through file selection and byte acquisition is a prefix of the
checked load. Parsing and the field visitor can add only later calls. -/
theorem calls_prefix (p : StartupRoute.Program lib cli) (f : Files I S)
    (explicit : Option String) :
    ∃ tail, (StartupRoute.load p.code f.service explicit).calls =
      calls (origin f explicit) ++ tail := by
  rw [StartupRoute.load_exact p]
  cases explicit with
  | some path =>
    unfold Config.load Config.loadPath
    cases h : f.service.readText path with
    | error => exact ⟨[],by simp [origin,calls,h]⟩
    | ok contents =>
      cases parsed : f.service.entries contents with
      | error => exact ⟨[.parse],by simp [origin,calls,h,parsed]⟩
      | ok fields => exact ⟨[.parse,.visit],by simp [origin,calls,h,parsed]⟩
  | none =>
    by_cases h : f.probe "regexrel.toml" = true
    · have yes : f.service.isFile "regexrel.toml" = true := h
      rw [Config.present_local _ yes]
      unfold Config.loadPath
      cases read : f.service.readText "regexrel.toml" with
      | error => exact ⟨[],by simp [origin,calls,h,localPath]⟩
      | ok contents =>
        cases parsed : f.service.entries contents with
        | error => exact ⟨[.parse],by simp [origin,calls,h,parsed,localPath]⟩
        | ok fields => exact ⟨[.parse,.visit],by simp [origin,calls,h,parsed,localPath]⟩
    · have no : f.service.isFile "regexrel.toml" = false := Bool.eq_false_iff.mpr h
      rw [Config.absent_local _ no]
      exact ⟨[],by simp [origin,calls,h,localPath]⟩

theorem read_text_iff (f : Files I S) (path s : String) :
    f.service.readText path = .ok s ↔ f.raw.readBytes path = .ok s.toUTF8 :=
  DiagnosticRoute.text_ok ..

def invalidFrame (f : Files I S) (path : String) : ByteArray :=
  MatchCLI.utf (MatchJSON.lit "configuration error: " ++
    MatchJSON.lit ("failed to read configuration " ++ f.displayPath path ++ ": " ++
      DiagnosticRoute.invalidMessage) ++ ['\n'])

theorem invalid_explicit_load (p : StartupRoute.Program lib cli) (f : Files I S)
    {path : String} {bytes : ByteArray} (raw : f.raw.readBytes path = .ok bytes)
    (bad : ¬ bytes.IsValidUTF8) :
    StartupRoute.load p.code f.service (some path) =
      ⟨[.read path],.error (.read (f.displayPath path) .invalidUtf8)⟩ := by
  rw [StartupRoute.load_exact p]
  exact Config.read_stops f.service path ((DiagnosticRoute.text_invalid _).mpr ⟨bytes,raw,bad⟩)

theorem invalid_local_load (p : StartupRoute.Program lib cli) (f : Files I S)
    (present : f.probe localPath = true)
    {bytes : ByteArray} (raw : f.raw.readBytes localPath = .ok bytes)
    (bad : ¬ bytes.IsValidUTF8) :
    StartupRoute.load p.code f.service none =
      ⟨[.probe localPath,.read localPath],.error (.read (f.displayPath localPath) .invalidUtf8)⟩ := by
  have yes : f.service.isFile "regexrel.toml" = true := present
  rw [StartupRoute.load_exact p,Config.present_local _ yes]
  rw [Config.read_stops f.service "regexrel.toml" ((DiagnosticRoute.text_invalid _).mpr ⟨bytes,raw,bad⟩)]
  rfl

theorem invalid_startup (p : StartupRoute.Program lib cli) (stores : Entry.Stores) (o : Options)
    (f : Files I S) (format : ParseFailure S → String) (path : String)
    (bad : (StartupRoute.load p.code f.service o.explicit).result =
      .error (.read (f.displayPath path) .invalidUtf8)) :
    StartupRoute.startup p.code stores o f.service (f.format format) =
      some (.error ⟨2,ByteArray.empty,invalidFrame f path⟩) := by
  unfold StartupRoute.startup
  rw [bad,p.exactCode]
  rfl

/-- A stale provenance claim cannot be rescued by the same effective settings
or the same command bytes. Use the selected vector, with its second file
probe disabled by the expanded reader. -/
def checkExpanded {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} [DecidableEq I]
    (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (a : BudgetedHeaders.Limit) (lim : Schema.Limits) (svc : Startup.Services)
    (bench : BinaryReads J) (args : List String) (selected : ExpandedReceipt.Origin)
    (f : Files I S) (format : ParseFailure S → String) (config : Origin I)
    (raw : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) :
    Option PairedReceipt.Pair := do
  let fields ← svc.parseFrom selected.argv
  guard (decide (Flags.recognize selected.argv = some fields))
  guard (origin f fields.options.explicit = config)
  ExpandedReceipt.check program target early a lim svc bench args selected f.service (f.format format)
    raw wire claim

theorem expanded_iff {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} [DecidableEq I]
    (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (a : BudgetedHeaders.Limit) (lim : Schema.Limits) (svc : Startup.Services)
    (bench : BinaryReads J) (args : List String) (selected : ExpandedReceipt.Origin)
    (f : Files I S) (format : ParseFailure S → String) (config : Origin I)
    (raw : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) (pair : PairedReceipt.Pair) :
    checkExpanded program target early a lim svc bench args selected f format config raw wire claim =
      some pair ↔
    ∃ fields, svc.parseFrom selected.argv = some fields ∧
      Flags.recognize selected.argv = some fields ∧ origin f fields.options.explicit = config ∧
      ExpandedReceipt.check program target early a lim svc bench args selected f.service (f.format format)
        raw wire claim = some pair := by
  unfold checkExpanded
  cases p : svc.parseFrom selected.argv with
  | none => simp [*]
  | some fields =>
    by_cases agrees : Flags.recognize selected.argv = some fields <;>
      by_cases h : origin f fields.options.explicit = config <;> simp [guard,agrees,h]

theorem invalid_excludes_expanded {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    [DecidableEq I] (program : VerifiedRoute.Program pg)
    (p : StartupRoute.Program pin.mir pg.guarded.image.cli)
    {target : String} {early : Bool} {a : BudgetedHeaders.Limit} {lim : Schema.Limits}
    {svc : Startup.Services} {bench : BinaryReads J} {args : List String}
    {selected : ExpandedReceipt.Origin} {f : Files I S} {format : ParseFailure S → String}
    {config : Origin I} {raw : List ClockSites.Reading} {wire : ByteArray} {claim : Delivery.Seen}
    {fields : Startup.Parsed}
    (parsed : svc.parseFrom selected.argv = some fields)
    {path : String} {bytes : ByteArray} (chosen : fields.options.explicit = some path)
    (read : f.raw.readBytes path = .ok bytes) (bad : ¬ bytes.IsValidUTF8) :
    checkExpanded program target early a lim svc bench args selected f format config raw wire claim =
      none := by
  cases h : checkExpanded program target early a lim svc bench args selected f format config raw wire claim with
  | none => rfl
  | some pair =>
    obtain ⟨_,actual,recognized,_,admitted⟩ := (expanded_iff ..).mp h
    have clap : HeaderRoute.Clap svc selected.argv :=
      fun _ readFields => actual.trans (recognized.symm.trans readFields)
    let original := pg.guarded.image
    have stopped := invalid_startup p original.entry.stores fields.options f format path (by
      rw [chosen,invalid_explicit_load p f read bad])
    rw [StartupRoute.startup_exact p original.loaded] at stopped
    cases (ExpandedReceipt.config_excludes_receipt program clap parsed (Option.some.inj stopped)).symm.trans admitted

variable {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}

def withFiles (svc : StartupEvidence.Services (ReadError I) J S)
    (f : Files I S) (format : ParseFailure S → String) : StartupEvidence.Services (ReadError I) J S :=
  {svc with config := f.service, format := f.format format}

def options (svc : StartupEvidence.Services I J S) (argv : List String) : Option Options :=
  (svc.argv.parseFrom argv).map (·.options) <|> StartupEvidence.parseMissing svc argv

/-- A configuration refusal carries both its original startup transcript
and the read that was selected for that same invocation. -/
def checkEarly [DecidableEq I] (p : StartupEvidence.Program pg)
    (svc : StartupEvidence.Services (ReadError I) J S) (f : Files I S)
    (format : ParseFailure S → String) (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading)
    (config : Origin I) (claim : StartupEvidence.Claim) : Bool :=
  let actual := withFiles svc f format
  match claim.origin with
  | .configuration invoked =>
    (options actual invoked.argv).any (fun o => decide (origin f o.explicit = config)) &&
      StartupEvidence.check p actual args io raw claim
  | _ => false

theorem early_iff [DecidableEq I] (p : StartupEvidence.Program pg)
    (svc : StartupEvidence.Services (ReadError I) J S) (f : Files I S)
    (format : ParseFailure S → String) (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading)
    (config : Origin I) (claim : StartupEvidence.Claim) :
    checkEarly p svc f format args io raw config claim = true ↔
    ∃ invoked o, claim.origin = .configuration invoked ∧
      options (withFiles svc f format) invoked.argv = some o ∧
      origin f o.explicit = config ∧
      StartupEvidence.check p (withFiles svc f format) args io raw claim = true := by
  unfold checkEarly
  cases h : claim.origin <;> simp only [reduceCtorEq, false_and, exists_false]
  rename_i invoked
  cases chosen : options (withFiles svc f format) invoked.argv with
  | none => simp [*]
  | some o => simp [chosen]

theorem early_no_file [DecidableEq I] {p : StartupEvidence.Program pg}
    {svc : StartupEvidence.Services (ReadError I) J S} {f : Files I S}
    {format args io raw config claim}
    (accepted : checkEarly p svc f format args io raw config claim = true) :
    claim.evidence = none :=
  StartupEvidence.check_no_file p _ _ _ _ ((early_iff ..).mp accepted).choose_spec.choose_spec.2.2.2

end RegexRel.SourceRelation.Checked.ConfigReceipt
