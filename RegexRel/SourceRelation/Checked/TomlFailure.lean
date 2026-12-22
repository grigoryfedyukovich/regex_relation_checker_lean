module

public import RegexRel.SourceRelation.Checked.ConfigSnapshot
public import RegexRel.SourceMatch.ConfigDiagnostics

/-! Diagnostics for bounded LF-delimited ASCII root assignments in the pinned
TOML service. Every physical line must fall in the profile, even after the
first failure. Structural parsing precedes Serde's ordered field visitor. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TomlFailure

open SourceMatch
open MatchRelG3ConfigFile (Entries)
open MatchRelG3CliEndpoint (wordMax)
open RegexConfig (Value Error)
open ConfigSnapshot (Snapshot)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def hspace (c : Char) : Bool := c == ' ' || c == '\t'

def bareChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
    ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

structure Slot where
  key : String
  keyOffset : Nat
  valueOffset : Nat
  valueSuffix : List Char

def slot (line : String) : Option Slot := do
  let keyOffset := (line.toList.takeWhile hspace).length
  let start := line.toList.drop keyOffset
  let key := start.takeWhile bareChar
  guard (!key.isEmpty)
  let following := start.drop key.length
  let equalsGap := (following.takeWhile hspace).length
  let '=' :: valueText := following.drop equalsGap | none
  let valueGap := (valueText.takeWhile hspace).length
  return ⟨String.ofList key,keyOffset,keyOffset + key.length + equalsGap + 1 + valueGap,
    valueText.drop valueGap⟩

inductive Row where
  | idle
  | assignment (location : Slot) (width : Nat) (value : Value)
  | malformed (location : Slot)

structure Line where
  raw : String
  row : Row

def missingOrAt (chars : List Char) : Bool :=
  match chars with
  | [] | '#' :: _ | '@' :: _ => true
  | _ => false

def valueWidth (location : Slot) : Nat :=
  ((String.ofList (location.valueSuffix.takeWhile (· != '#'))).trimAscii.copy).length

/-- A complete line contributes at most one bare key to the root table.
Malformed rows are missing an assignment value or begin that value with @. -/
def readRow (raw : String) : Option Row := do
  match ConfigDocument.readLine raw with
  | some [] => return .idle
  | some [(key,value)] =>
    let location ← slot raw
    guard (location.key = key)
    return .assignment location (valueWidth location) value
  | some (_ :: _ :: _) => none
  | none =>
    guard (ConfigDocument.clean raw)
    let location ← slot raw
    guard (missingOrAt location.valueSuffix)
    return .malformed location

def Row.entries : Row → Option Entries
  | .idle => some []
  | .assignment location _ value => some [(location.key,value)]
  | .malformed _ => none

def readLines : List String → Option (List Line)
  | [] => some []
  | raw :: rest => do
    let row ← readRow raw
    let tail ← readLines rest
    return ⟨raw,row⟩ :: tail

def entries : List Line → Option Entries
  | [] => some []
  | line :: rest => do
    let field ← line.row.entries
    let tail ← entries rest
    return field ++ tail

inductive Cause where
  | valueStart (atEof : Bool)
  | duplicate (key : String)
  | field (error : Error) (value : Value)

structure Issue where
  number : Nat
  raw : String
  offset : Nat
  width : Nat
  cause : Cause

def valueStart (n : Nat) (raw : String) (p : Slot) (rest : List Line) : Issue :=
  ⟨n,raw,p.valueOffset,1,.valueStart (rest.isEmpty && p.valueSuffix.isEmpty)⟩

def duplicate (n : Nat) (raw : String) (p : Slot) : Issue :=
  ⟨n,raw,p.keyOffset,1,.duplicate p.key⟩

def fieldIssue (n : Nat) (raw : String) (p : Slot) (width : Nat)
    (v : Value) (e : Error) : Issue :=
  match e with
  | .unknownKey _ => ⟨n,raw,p.keyOffset,p.key.length,.field e v⟩
  | _ => ⟨n,raw,p.valueOffset,width,.field e v⟩

def structural : Nat → List String → List Line → Option Issue
  | _, _, [] => none
  | n, seen, line :: rest =>
    match line.row with
    | .idle => structural (n + 1) seen rest
    | .malformed p => some (valueStart n line.raw p rest)
    | .assignment p _ _ =>
      if p.key ∈ seen then some (duplicate n line.raw p)
      else structural (n + 1) (p.key :: seen) rest

def visitor : Nat → RegexConfig.Config → List Line → Option Issue
  | _, _, [] => none
  | n, cfg, line :: rest =>
    match line.row with
    | .idle => visitor (n + 1) cfg rest
    | .malformed _ => none
    | .assignment p width value =>
      match RegexConfig.fileField wordMax p.key value cfg with
      | .ok next => visitor (n + 1) next rest
      | .error e => some (fieldIssue n line.raw p width value e)

def selectIssue (lines : List Line) : Option Issue :=
  (structural 1 [] lines).orElse fun _ => visitor 1 RegexConfig.defaults lines

def textIssue (contents : String) : Option Issue := do
  let raw := contents.splitOn "\n"
  guard (raw.length ≤ 256)
  let lines ← readLines raw
  selectIssue lines

def recognize (bytes : ByteArray) : Option Issue := do
  let contents ← String.fromUTF8? bytes
  textIssue contents

def expectedType : String → String
  | "max_product_states" | "max_repeat" => "usize"
  | "timeout_ms" => "u64"
  | "dot_matches_newline" => "a boolean"
  | "ci_exit_code" => "i32"
  | _ => ""

def valueText : Value → String
  | .integer i => "integer `" ++ toString i ++ "`"
  | .boolean b => "boolean `" ++ toString b ++ "`"
  | .text s => "string \"" ++ s ++ "\""
  | .other => ""

def expectedFields : String :=
  "`alphabet`, `max_product_states`, `timeout_ms`, `max_repeat`, `dot_matches_newline`, `ci_exit_code`"

def message : Cause → String
  | .valueStart true => ""
  | .valueStart false => "invalid string\nexpected `\"`, `'`"
  | .duplicate key => "duplicate key `" ++ key ++ "` in document root"
  | .field (.unknownKey key) _ =>
    "unknown field `" ++ key ++ "`, expected one of " ++ expectedFields
  | .field (.wrongType "alphabet") _ => "wanted string or table"
  | .field (.wrongType key) v =>
    "invalid type: " ++ valueText v ++ ", expected " ++ expectedType key
  | .field (.numericRange key) v =>
    "invalid value: " ++ valueText v ++ ", expected " ++ expectedType key
  | .field _ _ => ""

def padding (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def render (i : Issue) : String :=
  let number := toString i.number
  let gutter := padding ' ' (number.length + 1) ++ "|"
  "TOML parse error at line " ++ number ++ ", column " ++ toString (i.offset + 1) ++ "\n" ++
    gutter ++ "\n" ++ number ++ " | " ++ i.raw ++ "\n" ++ gutter ++ " " ++
    padding ' ' i.offset ++ padding '^' i.width ++ "\n" ++ message i.cause ++ "\n"

def body (bytes : ByteArray) : Option String := render <$> recognize bytes

def frame (path body : String) : String :=
  "configuration error: " ++ ("invalid configuration " ++ path ++ ": " ++ body) ++ "\n"

def diagnostic (path : String) (bytes : ByteArray) : Option String := frame path <$> body bytes

theorem readRow_entries {raw : String} {row : Row} (ok : readRow raw = some row) :
    ConfigDocument.readLine raw = row.entries := by
  unfold readRow at ok
  cases h : ConfigDocument.readLine raw with
  | none =>
    simp only [h] at ok
    cases clean : ConfigDocument.clean raw with
    | false => simp [guard,clean] at ok
    | true =>
      simp only [guard,clean,↓reduceIte,Bind.bind,Option.bind_some,pure] at ok
      obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      by_cases bad : missingOrAt p.valueSuffix = true
      · simp [bad] at rest
        subst row
        rfl
      · simp [bad] at rest
  | some fields =>
    cases fields with
    | nil =>
      have same : row = .idle := by simpa [h,eq_comm,pure] using ok
      subst row
      rfl
    | cons f tail =>
      cases tail with
      | nil =>
        obtain ⟨key,v⟩ := f
        simp only [h] at ok
        obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp ok
        by_cases same : p.key = key
        · simp [guard,same] at rest
          subst row
          exact congrArg (fun k => some [(k,v)]) same.symm
        · simp [guard,same] at rest
      | cons x xs => simp [h] at ok

theorem readLines_entries {raw : List String} {lines : List Line} (ok : readLines raw = some lines) :
    ConfigDocument.readRows raw = entries lines := by
  induction raw generalizing lines with
  | nil =>
    have same : lines = [] := by simpa [readLines,eq_comm] using ok
    subst lines
    rfl
  | cons first rest ih =>
    rw [readLines] at ok
    obtain ⟨r,read,after⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ls,tail,same⟩ := Option.bind_eq_some_iff.mp after
    change some (⟨first,r⟩ :: ls) = some lines at same
    obtain rfl := (Option.some.inj same).symm
    simp [ConfigDocument.readRows,entries,readRow_entries read,ih tail]

theorem structural_none_of_distinct {lines : List Line} {fields : Entries}
    (read : entries lines = some fields) (distinct : (fields.map Prod.fst).Nodup)
    (n : Nat) (seen : List String) (fresh : ∀ key ∈ fields.map Prod.fst, key ∉ seen) :
    structural n seen lines = none := by
  induction lines generalizing fields n seen with
  | nil => rfl
  | cons line rest ih =>
    obtain ⟨raw,row⟩ := line
    cases row with
    | idle =>
      simp [entries,Row.entries] at read
      exact ih read distinct n.succ seen fresh
    | malformed p => simp [entries,Row.entries] at read
    | assignment p width value =>
      simp only [entries,Row.entries,Bind.bind,Option.bind_some,pure] at read
      obtain ⟨tail,got,eq⟩ := Option.bind_eq_some_iff.mp read
      change some ((p.key,value) :: tail) = some fields at eq
      obtain rfl := (Option.some.inj eq).symm
      simp only [List.map_cons,List.nodup_cons] at distinct
      have free : p.key ∉ seen := fresh _ (by simp)
      have next : ∀ key ∈ tail.map Prod.fst, key ∉ p.key :: seen := by
        intro key mem inSeen
        rcases List.mem_cons.mp inSeen with same | old
        · subst key
          exact distinct.1 mem
        · exact (fresh key (by simp [mem])) old
      simp [structural,free,ih got distinct.2 (n + 1) _ next]

theorem visitor_no_success {n lines issue} {cfg : RegexConfig.Config}
    (failed : visitor n cfg lines = some issue) {fields : Entries} (read : entries lines = some fields)
    (seen : List String) (result : RegexConfig.Config) :
    RegexConfig.fileFields wordMax fields seen cfg ≠ .ok result := by
  induction lines generalizing n fields cfg seen with
  | nil => simp [visitor] at failed
  | cons line rest ih =>
    obtain ⟨raw,row⟩ := line
    cases row with
    | idle =>
      simp [entries,Row.entries] at read
      exact ih failed read seen
    | malformed p => simp [entries,Row.entries] at read
    | assignment p width value =>
      simp only [entries,Row.entries,Bind.bind,Option.bind_some,pure] at read
      obtain ⟨tail,got,eq⟩ := Option.bind_eq_some_iff.mp read
      change some ((p.key,value) :: tail) = some fields at eq
      obtain rfl := (Option.some.inj eq).symm
      rw [RegexConfig.fileFields]
      by_cases found : p.key ∈ seen
      · simp only [List.contains_iff_mem,found,↓reduceIte]
        change Except.error (Error.duplicateKey p.key) ≠ Except.ok result
        simp
      · cases visit : RegexConfig.fileField wordMax p.key value cfg with
        | error e => simp [found,Bind.bind,Except.bind]
        | ok next =>
          simp only [visitor,visit] at failed
          simpa [found,visit,Bind.bind,Except.bind] using ih failed got (p.key :: seen)

theorem textIssue_no_decode {contents : String} {issue : Issue}
    (found : textIssue contents = some issue) : ConfigDocument.decode contents = none := by
  cases dec : ConfigDocument.decode contents with
  | none => rfl
  | some values =>
    obtain ⟨fields,cfg⟩ := values
    have decoded := (ConfigDocument.decode_iff ..).mp dec
    have got := (ConfigDocument.readRows_iff ..).mpr decoded.2.1
    unfold textIssue at found
    simp only [guard,decoded.1,↓reduceIte,Bind.bind,Option.bind_some,pure] at found
    obtain ⟨lines,read,selected⟩ := Option.bind_eq_some_iff.mp found
    rw [readLines_entries read] at got
    have parsed := structural_none_of_distinct got (ConfigDocument.no_duplicate dec) 1 [] (by simp)
    have visited : visitor 1 RegexConfig.defaults lines = some issue := by
      simpa [selectIssue,parsed,Option.orElse] using selected
    exact absurd decoded.2.2 (visitor_no_success visited got [] cfg)

theorem body_no_decode {bytes : ByteArray} {msg : String} (ok : body bytes = some msg) :
    ∃ contents, bytes = contents.toUTF8 ∧ ConfigDocument.decode contents = none := by
  unfold body recognize at ok
  obtain ⟨issue,got,_⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨contents,utf,found⟩ := Option.bind_eq_some_iff.mp got
  exact ⟨contents,(MatchJSON.utf8_iff ..).mp utf,textIssue_no_decode found⟩

/-- At the original receipt's TOML boundary, every recognized error is a
failed from_str call. Its Display bytes are computed by body. -/
theorem load_stops {bytes : ByteArray} {msg path : String} {explicit : Option String}
    (ok : body bytes = some msg) (selected : path = explicit.getD ConfigReceipt.localPath) :
    Config.load (Snapshot.file path bytes).files.service explicit =
      ⟨ConfigSnapshot.probeCalls explicit ++ [.read path,.parse],.error (.parse path (.document ()))⟩ := by
  obtain ⟨contents,rfl,bad⟩ := body_no_decode ok
  let f := (Snapshot.file path contents.toUTF8).files
  have read : f.service.readText path = .ok contents :=
    (ConfigReceipt.read_text_iff ..).mpr (ConfigSnapshot.bytes_read ..)
  have parse : f.service.entries contents = .error () := by
    change ConfigSnapshot.decodeEntries contents = _
    simp [ConfigSnapshot.decodeEntries,bad]
  have stops := Config.document_stops f.service path contents read parse
  change Config.loadPath f.service path = ⟨[.read path,.parse],.error (.parse path (.document ()))⟩ at stops
  cases explicit with
  | some p =>
    change path = p at selected
    subst p
    exact stops
  | none =>
    change path = ConfigReceipt.localPath at selected
    subst path
    have present : f.service.isFile "regexrel.toml" = true := by
      simp [f,ConfigReceipt.Files.service,Snapshot.files,ConfigReceipt.localPath,Except.isOk,Except.toBool]
    rw [Config.present_local _ present]
    rw [show "regexrel.toml" = ConfigReceipt.localPath from rfl,stops]
    rfl

theorem startup_stops (input : MatchRelG3CliEndpoint.Input)
    {bytes : ByteArray} {msg path : String} (ok : body bytes = some msg)
    (selected : path = input.options.explicit.getD ConfigReceipt.localPath) :
    Config.startup input (Snapshot.file path bytes).files.service
        ((Snapshot.file path bytes).files.format (fun _ => msg)) =
      .error ⟨2,ByteArray.empty,(frame path msg).toUTF8⟩ := by
  have failed := congrArg Config.Load.result (load_stops ok selected)
  rw [Config.file_precedes_validation _ _ _ failed]
  change _ = Except.error (MatchCLI.inputError (frame path msg).toUTF8)
  have utf : MatchCLI.utf (MatchJSON.lit "configuration error: " ++
      MatchJSON.lit ("invalid configuration " ++ path ++ ": " ++ msg) ++ ['\n']) =
      (frame path msg).toUTF8 := by
    unfold MatchCLI.utf MatchJSON.lit frame
    rw [← String.toList_append]
    change (String.ofList _).toUTF8 = _
    rw [show ['\n'] = "\n".toList from rfl,← String.toList_append,String.ofList_toList]
  change Except.error (MatchCLI.inputError (MatchCLI.utf (MatchJSON.lit "configuration error: " ++
    MatchJSON.lit ("invalid configuration " ++ path ++ ": " ++ msg) ++ ['\n']))) = _
  rw [utf]

end RegexRel.SourceRelation.Checked.TomlFailure
