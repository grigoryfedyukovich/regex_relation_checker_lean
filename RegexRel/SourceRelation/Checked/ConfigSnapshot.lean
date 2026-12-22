module

public import RegexRel.SourceRelation.Checked.ConfigDocument
public import RegexRel.SourceRelation.Checked.ConfigReceipt

/-! Closed snapshots for the explicit file, implicit local file and
default branches. A missing explicit path is an observed ENOENT result.
A missing snapshot never supplies that observation. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ConfigSnapshot

open SourceMatch
open MatchRelG3ConfigFile (Entries Failure ParseFailure)
open MatchRelG3CliEndpoint (Input wordMax)
open DiagnosticRoute (ReadError)
open ConfigReceipt (Files localPath)
open ConfigDocument (Rows)
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

inductive Snapshot where
  | defaults
  | missing (path : String)
  | file (path : String) (bytes : ByteArray)
  deriving DecidableEq

def missingText := "No such file or directory (os error 2)"

def decodeEntries (s : String) : Except Unit Entries :=
  match ConfigDocument.decode s with
  | some (xs,_) => .ok xs
  | none => .error ()

def Snapshot.files (x : Snapshot) : Files Unit Unit :=
  let data := fun q => match x with
    | .file p bs => if q = p then .ok bs else .error ()
    | _ => .error ()
  ⟨fun q => (data q).isOk,⟨data,fun _ => missingText⟩,decodeEntries,id⟩

/-- No TOML diagnostic is fabricated. The document gate fails before
invoking the process checker on an unsupported or ill-typed document. -/
def display : ParseFailure Unit → String := fun _ => "unsupported TOML"

def addresses (x : Snapshot) (path : Option String) : Bool :=
  match x with
  | .defaults => path.isNone
  | .missing p => decide (path = some p)
  | .file p _ => decide (p = path.getD localPath)

def supported : Snapshot → Bool
  | .file _ bytes =>
    match String.fromUTF8? bytes with
    | none => true
    | some s => (ConfigDocument.decode s).isSome
  | _ => true

def allowed (x : Snapshot) (path : Option String) : Bool := addresses x path && supported x

theorem explicit_only {x : Snapshot} {p : String} (ok : allowed x (some p) = true) :
    x = .missing p ∨ ∃ b, x = .file p b ∧ supported (.file p b) = true := by
  cases x <;> simp [allowed,addresses,supported] at ok ⊢ <;> grind

theorem local_only {x : Snapshot} (ok : allowed x none = true) :
    x = .defaults ∨ ∃ b, x = .file localPath b ∧ supported (.file localPath b) = true := by
  cases x <;> simp [allowed,addresses,supported] at ok ⊢; grind

theorem path_unique {p q : String} {x : Snapshot} (hp : allowed x (some p) = true)
    (hq : allowed x (some q) = true) : p = q := by
  have a := explicit_only hp
  have b := explicit_only hq
  grind

theorem bytes_read (p : String) (bs : ByteArray) :
    (Snapshot.file p bs).files.raw.readBytes p = .ok bs := by
  simp [Snapshot.files]

theorem local_origin (bs : ByteArray) :
    ConfigReceipt.origin (Snapshot.file localPath bs).files none = .local (.ok bs) := by
  simp [ConfigReceipt.origin,Snapshot.files,Except.isOk,Except.toBool]

theorem explicit_origin (p : String) (bs : ByteArray) :
    ConfigReceipt.origin (Snapshot.file p bs).files (some p) = .explicit p (.ok bs) := by
  simp [ConfigReceipt.origin,bytes_read]

theorem typed_file (p : String) (s : String) :
    supported (.file p s.toUTF8) = true ↔ ∃ fields c, ConfigDocument.decode s = some (fields,c) := by
  have h : String.fromUTF8? s.toUTF8 = some s := (MatchJSON.utf8_iff ..).mpr rfl
  simp only [supported,h,Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨xs,c⟩,ok⟩ => ⟨xs,c,ok⟩,fun ⟨xs,c,ok⟩ => ⟨(xs,c),ok⟩⟩

theorem typed_load {p : String} {s : String} {fields c} (ok : ConfigDocument.decode s = some (fields,c)) :
    Config.loadPath (Snapshot.file p s.toUTF8).files.service p =
      ⟨[.read p,.parse,.visit],.ok c⟩ := by
  have read := (ConfigReceipt.read_text_iff (Snapshot.file p s.toUTF8).files p s).mpr (bytes_read ..)
  have visit := ((MatchRelG3ConfigFile.captured_deserialize_exact wordMax fields).trans
    ((ConfigDocument.decode_iff ..).mp ok).2.2)
  have parsed : (Snapshot.file p s.toUTF8).files.service.entries s = .ok fields := by
    change decodeEntries s = _
    simp [decodeEntries,ok]
  unfold Config.loadPath
  rw [read]
  simp only [parsed,visit]
  rfl

def probeCalls (path : Option String) : List Config.FileCall :=
  if path.isSome then [] else [.probe localPath]

theorem selected_file {p : String} {path : Option String} {bs : ByteArray}
    (ok : allowed (.file p bs) path = true) :
    p = path.getD localPath ∧
    Config.load (Snapshot.file p bs).files.service path =
      let out := Config.loadPath (Snapshot.file p bs).files.service p
      ⟨probeCalls path ++ out.calls,out.result⟩ := by
  obtain ⟨addr,_⟩ := Bool.and_eq_true_iff.mp ok
  have same : p = path.getD localPath := of_decide_eq_true addr
  refine ⟨same,?_⟩
  subst p
  cases path with
  | some => rfl
  | none =>
    apply Config.present_local
    simp [ConfigReceipt.Files.service,Snapshot.files,localPath,Except.isOk,Except.toBool]

theorem invalid_read {p : String} {path : Option String} {bs : ByteArray}
    (ok : allowed (.file p bs) path = true) (bad : ¬ bs.IsValidUTF8) :
    Config.load (Snapshot.file p bs).files.service path =
      ⟨probeCalls path ++ [.read p],.error (.read p .invalidUtf8)⟩ := by
  have no := (DiagnosticRoute.text_invalid ((Snapshot.file p bs).files.raw.readBytes p)).mpr
    ⟨bs,bytes_read ..,bad⟩
  rw [(selected_file ok).2, Config.read_stops _ _ no]
  rfl

theorem missing_load (p : String) :
    Config.load (Snapshot.missing p).files.service (some p) =
      ⟨[.read p],.error (.read p (.io ()))⟩ := rfl

theorem default_load :
    Config.load Snapshot.defaults.files.service none =
      ⟨[.probe localPath,.defaults],.ok RegexConfig.defaults⟩ := by
  exact Config.absent_local _ rfl

def Raw (x : Snapshot) (path : Option String) (c : RegexConfig.Config) : Prop :=
  (x = .defaults ∧ path = none ∧ c = RegexConfig.defaults) ∨
  ∃ p s fields, x = .file p s.toUTF8 ∧ p = path.getD localPath ∧
    ConfigDocument.decode s = some (fields,c) ∧ (fields.map Prod.fst).Nodup ∧
    Rows (s.splitOn "\n") fields ∧ RegexConfig.loadRaw wordMax (.ok fields) = .ok c

theorem load_iff (x : Snapshot) (path : Option String) (c : RegexConfig.Config) :
    allowed x path = true ∧ (Config.load x.files.service path).result = .ok c ↔ Raw x path c := by
  constructor
  · rintro ⟨gate,got⟩
    cases x with
    | defaults =>
      have same : path = none := by simpa [allowed,addresses,supported] using gate
      subst path
      rw [default_load] at got
      exact .inl ⟨rfl,rfl,(Except.ok.inj got).symm⟩
    | missing p =>
      have same : path = some p := by simpa [allowed,addresses,supported] using gate
      subst path
      rw [missing_load] at got
      contradiction
    | file p bs =>
      cases read : String.fromUTF8? bs with
      | none =>
        have invalid : ¬ bs.IsValidUTF8 := by
          intro valid; simp [String.fromUTF8?,valid] at read
        rw [invalid_read gate invalid] at got
        contradiction
      | some s =>
        have exactBytes := (MatchJSON.utf8_iff ..).mp read
        subst bs
        obtain ⟨xs,v,h⟩ := (typed_file p s).mp (Bool.and_eq_true_iff.mp gate).2
        obtain ⟨same,load⟩ := selected_file gate
        rw [load] at got
        change (Config.loadPath (Snapshot.file p s.toUTF8).files.service p).result = .ok c at got
        rw [typed_load h] at got
        obtain rfl := Except.ok.inj got
        exact .inr ⟨p,s,xs,rfl,same,h,ConfigDocument.no_duplicate h,((ConfigDocument.decode_iff ..).mp h).2⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨p,s,fields,rfl,same,decoded,_⟩)
    · exact ⟨rfl,rfl⟩
    · have gate : allowed (.file p s.toUTF8) path = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,(typed_file ..).mpr ⟨_,_,decoded⟩⟩
      refine ⟨gate,?_⟩
      rw [(selected_file gate).2,typed_load decoded]

/-- The six CLI stores precede validation. A zero in the file can be
repaired by an override, whereas duplicate fields cannot. -/
theorem resolve_iff (input : Input) (x : Snapshot) (v : RegexConfig.Config) :
    allowed x input.options.explicit = true ∧ input.resolve x.files.service = .ok v ↔
    ∃ c, Raw x input.options.explicit c ∧ v = Config.writes input.options.flags c ∧
      RegexConfig.ValidConfig v := by
  rw [← Config.resolved_eq,Config.resolved_iff]
  constructor
  · rintro ⟨gate,c,got,eq,valid⟩
    exact ⟨c,(load_iff ..).mp ⟨gate,got⟩,eq,valid⟩
  · rintro ⟨c,r,eq,valid⟩
    obtain ⟨gate,got⟩ := (load_iff ..).mpr r
    exact ⟨gate,c,got,eq,valid⟩

end RegexRel.SourceRelation.Checked.ConfigSnapshot
