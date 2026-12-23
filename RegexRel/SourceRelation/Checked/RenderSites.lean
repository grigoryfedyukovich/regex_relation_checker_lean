module

public import RegexRel.SourceRelation.Checked.CliFix04

public import RegexRel.SourceRelation.Publication
public import RegexRel.SourceMatch.JsonOut
public import RegexRel.MatchRelA4ReportLeaves
public import RegexRel.SourceMatch.TextOutFormat

/-! Normal publication of successful relation analyses. The selector,
query dispatch, field choices, timing edits, diagnostics and print suffix
come from cli.mir. The entry contract supplies the original validated
BackendReport, no orientation probe, and no syntax or input diagnostic.
Serde layout, successful library returns, allocation, duration capture and
the target pointer width have separate contracts. The selected JSON
patches and text lookup actually operate on UTF-8 bytes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RenderSites

open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RustSearchFound (RelationTag)
open RegexAbsenceCertificate (Prepared)
open Publication (Options)
open SourceMatch
open SourceMatch.Artifact (rows)
open SourceMatch.PublicPin (Body Bound cli16620)
open SourceMatch.ProcessPin (cli18819 cli19058 cli19536 cli20643 cli20665 cli20680)
open MatchJSON (Text Settings Phases lit quoted sum)
open MatchCLI (utf)
open MatchRelA4CliTiming (pinnedTimingLine timingInputs)
open MatchRelA4CliDraft (pinnedDraft layout joinDraft)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Branch where
  zero : Nat
  nonzero : Nat
  deriving DecidableEq, Repr

def Branch.go (d : Branch) (v : Bool) := if v then d.nonzero else d.zero

structure Patch where
  field : String
  saved : Nat
  current : Nat
  success : Nat
  deriving DecidableEq, Repr

structure JsonCode where
  saved135 : Nat
  saved136 : Nat
  first : Patch
  second : Patch
  forward : Bool
  lineFeed : Bool
  deriving DecidableEq, Repr

structure Formats where
  overlap : String
  includes : String
  left : String
  right : String
  fallbackPre : String
  fallbackPost : String
  empty : String
  dash : String
  reason : List String
  states : List String
  timer : List (String × Nat)
  trailing : String
  deriving DecidableEq, Repr

structure TextCode where
  formats : Formats
  checkLeft : Branch
  checkRight : Branch
  flag : Nat
  someWitness : Nat
  absent : Nat
  empty : Nat
  overlap : Nat
  includes : Nat
  equivalent : Nat
  left : String
  right : String
  diagnostic : Nat
  stats : Branch
  unknown : Branch
  placeholder : String
  backwards : Bool
  lineFeed : Bool
  deriving DecidableEq, Repr

structure Program where
  selector : Nat
  choose : Branch
  json : JsonCode
  text : TextCode
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨6,⟨109,88⟩,
    ⟨5,6,⟨"rendering_ms",135,5,100⟩,⟨"total_ms",136,6,104⟩,true,true⟩,
    ⟨⟨"shortest witness: ","witness in left only: ","witness in left only: ",
       "witness in right only: ","distinguishing witness (","): ","witness in language: ",
       "-",pinnedDraft.reason,pinnedDraft.states,pinnedTimingLine.parts,pinnedTimingLine.trailing⟩,
      ⟨23,22⟩,⟨21,24⟩,7,5,45,10,13,12,11,"left_only","right_only",47,
      ⟨80,82⟩,⟨112,82⟩,"__REGEXREL_TIMING_LINE__",true,false⟩⟩

abbrev Input := Array String

def row (ls : Input) (line : Nat) : Option String :=
  ls[line-1]?.map fun r => r.trimAscii.copy

def number (s mark : String) : Option Nat := do
  let [_,rest] := s.splitOn mark | none
  (rest.takeWhile Char.isDigit).copy.toNat?

def stringArg (s : String) : Option String := do
  let [_,name,_] := s.splitOn "\"" | none
  return name

def branch (s : String) : Option Branch := do
  return ⟨← number s "0: bb", ← number s "otherwise: bb"⟩

def readPatch (ls : Input) (line cont : Nat) : Option Patch := do
  return ⟨← stringArg (← row ls line), ← number (← row ls (line+2)) ", copy _",
    ← number (← row ls (line+1)) "Timings).", ← number (← row ls cont) "0: bb"⟩

def printSuffix (s : String) : Option Bool :=
  if s.endsWith r###"const b"\xc0\x01\n\x00";"### then some true
  else if s.endsWith r###"const b"\xc0\x00";"### then some false
  else none

def order (s : String) : Option Bool :=
  if s.contains "::find::<" then some true
  else if s.contains "::rfind::<" then some false
  else none

/-- The format strings in these blocks use one literal-length byte per
nonempty ASCII piece and one placeholder byte per argument. Re-encoding
checks the target, literal lengths, separators and terminator. -/
def formatsAt (ls : Input) (line : Nat) (dest : String) : Option (List String) := do
  let src ← row ls line
  let data ← stringArg src
  let parts := ((data.dropEnd 4).copy.splitOn "\\xc0").map fun piece =>
    (piece.drop (if piece.startsWith "\\x" then 4 else 2)).copy
  if src.toList = TextOut.Format.constant dest parts ∧ parts.all TextOut.Format.supported
    then some parts else none

theorem formats_checked {ls : Input} {line : Nat} {dest : String} {parts : List String}
    (ok : formatsAt ls line dest = some parts) :
    (row ls line).map String.toList = some (TextOut.Format.constant dest parts) ∧
    parts.all TextOut.Format.supported = true := by
  unfold formatsAt at ok
  cases h : row ls line with
  | none => rw [h] at ok; contradiction
  | some src =>
    simp only [h,Bind.bind,Option.bind_some] at ok
    cases f : stringArg src with
    | none => rw [f] at ok; contradiction
    | some data =>
      rw [f,Option.bind_some] at ok
      split at ok
      · rename_i checked
        injection ok with eq
        subst parts
        exact ⟨congrArg some checked.1, checked.2⟩
      · contradiction

def readFormats (ls : Input) : Option Formats := do
  let [overlap,""] ← formatsAt ls 19982 "_22" | none
  let [includes,""] ← formatsAt ls 19997 "_30" | none
  let [left,""] ← formatsAt ls 20051 "_42" | none
  let [right,""] ← formatsAt ls 20066 "_50" | none
  let [pre,post,""] ← formatsAt ls 20086 "_61" | none
  let [empty,""] ← formatsAt ls 20101 "_69" | none
  let dash ← stringArg (← row ls 20685)
  let reason ← formatsAt ls 20199 "_100"
  let states ← formatsAt ls 20387 "_171"
  let timer ← formatsAt ls 19140 "_20"
  let fields ← (List.range 7).mapM fun i => do number (← row ls (19096+i)) "(*_1)."
  let last ← timer.getLast?
  return ⟨overlap,includes,left,right,pre,post,empty,dash,reason,states,timer.zip fields,last⟩

/-- One-based rows refer to the frozen CLI capture. This projection is
usable on edited operands before checking the enclosing programs. -/
def candidate (ls : Input) : Option Program := do
  let w ← row ls 19925
  let q ← row ls 19940
  let json : JsonCode :=
    ⟨← number (← row ls 17488) "Timings).",← number (← row ls 17489) "Timings).",
      ← readPatch ls 17536 17547, ← readPatch ls 17552 17568, ← order (← row ls 18988),
      ← printSuffix (← row ls 17585)⟩
  let text : TextCode :=
    ⟨← readFormats ls,← branch (← row ls 20046),← branch (← row ls 20042),
      ← number (← row ls 17604) "(_1.",← number w "1: bb",← number w "0: bb",
      ← number q "0: bb",← number q "1: bb",← number q "2: bb",← number q "3: bb",
      ← stringArg (← row ls 20011),← stringArg (← row ls 20031),
      ← number (← row ls 20141) "2: bb",← branch (← row ls 20325),← branch (← row ls 20335),
      ← stringArg (← row ls 8),!(← order (← row ls 17630)),← printSuffix (← row ls 17679)⟩
  return ⟨← number (← row ls 17478) "(_1.",← branch (← row ls 17479),json,text⟩

def selected : List Body := [cli16620,cli18819,cli19058,cli19536,cli20643,cli20665,cli20680]

def promoted (ls : Input) (line : Nat) (id ty value : String) : Bool :=
  let defn := ["const render_text::promoted[" ++ id ++ "]: &" ++ ty ++ " = {",
    "    let mut _0: &regexrel::" ++ ty ++ ";","    let mut _1: regexrel::" ++ ty ++ ";",
    "","    bb0: {","        _1 = " ++ value ++ ";","        _0 = &_1;",
    "        return;","    }","}",""]
  (ls.extract (line-1) (line-1+defn.length)).toList == defn

def promotions (ls : Input) : Bool :=
  row ls 8 == some "const TIMING_PLACEHOLDER: &str = const \"__REGEXREL_TIMING_LINE__\";" &&
    promoted ls 20610 "0" "Verdict" "regexrel::Verdict::Unknown" &&
    promoted ls 20621 "1" "Verdict" "No" &&
    promoted ls 20632 "2" "Query" "regexrel::Query::Match"

def decode (cli : String) : Option Program :=
  let raw := rows cli
  let ls := raw.toArray
  match candidate ls with
  | none => none
  | some p => if p = canonical ∧ promotions ls ∧ selected.all (·.check raw) then some p else none

/-- Fix 04 formats the same relation witnesses and uses a separate timing
field emitted after the draft. No text search is used in this route. -/
def readFormats04 (ls : Input) : Option Formats := do
  let [overlap,""] ← formatsAt ls 27744 "_22" | none
  let [includes,""] ← formatsAt ls 27759 "_30" | none
  let [left,""] ← formatsAt ls 27813 "_42" | none
  let [right,""] ← formatsAt ls 27828 "_50" | none
  let [pre,post,""] ← formatsAt ls 27848 "_61" | none
  let [empty,""] ← formatsAt ls 27863 "_69" | none
  let dash ← stringArg (← row ls 20685)
  let reason ← formatsAt ls 27961 "_100"
  let states ← formatsAt ls 28143 "_169"
  let timer ← formatsAt ls 19140 "_20"
  let fields ← (List.range 7).mapM fun i => do number (← row ls (19096+i)) "(*_1)."
  let last ← timer.getLast?
  return ⟨overlap,includes,left,right,pre,post,empty,dash,reason,states,timer.zip fields,last⟩

def promotions04 (ls : Input) : Bool :=
  let definition := fun name ty literal =>
    [name ++ ": &" ++ ty ++ " = {", "    let mut _0: &regexrel::" ++ ty ++ ";",
      "    let mut _1: regexrel::" ++ ty ++ ";", "    bb0: {", "        _1 = " ++ literal ++ ";",
      "        _0 = &_1;", "        return;", "    }", "}"]
  (ls.extract 27294 27303).toList ==
      definition "const shows_statistics::promoted[0]" "Verdict" "regexrel::Verdict::Unknown" &&
    (ls.extract 28342 28351).toList ==
      definition "const render_text::promoted[0]" "Verdict" "No" &&
    (ls.extract 28351 28360).toList ==
      definition "const render_text::promoted[1]" "Query" "regexrel::Query::Match"

structure Program04 where
  selector : Nat
  choose : Branch
  json : JsonCode
  text : TextCode
  append : Branch
  showSwitch : Branch
  deriving DecidableEq, Repr

def canonical04 : Program04 :=
  ⟨canonical.selector,canonical.choose,canonical.json,
    { canonical.text with
      stats := ⟨109,81⟩
      unknown := ⟨2,1⟩
      placeholder := ""
      backwards := false },
    ⟨121,116⟩,⟨2,1⟩⟩

/-- Capture the relation formats, the statistics guard and the true/false
append edges directly from the new control flow. -/
def candidate04 (ls : Input) : Option Program04 := do
  let w ← row ls 27687
  let q ← row ls 27702
  let json : JsonCode :=
    ⟨← number (← row ls 26906) "Timings).",← number (← row ls 26907) "Timings).",
      ← readPatch ls 26954 26965, ← readPatch ls 26970 26986, ← order (← row ls 18988),
      ← printSuffix (← row ls 27003)⟩
  let text : TextCode :=
    ⟨← readFormats04 ls,← branch (← row ls 27808),← branch (← row ls 27804),
      ← number (← row ls 27022) "(_1.",← number w "1: bb",← number w "0: bb",
      ← number q "0: bb",← number q "1: bb",← number q "2: bb",← number q "3: bb",
      ← stringArg (← row ls 27773),← stringArg (← row ls 27793),
      ← number (← row ls 27903) "2: bb",← branch (← row ls 28091),
      ← branch (← row ls 27276),"",false,← printSuffix (← row ls 27085)⟩
  return ⟨← number (← row ls 26896) "(_1.",← branch (← row ls 26897),json,text,
    ← branch (← row ls 27049),← branch (← row ls 27276)⟩

def imageBound04 (ls : Input) : Bool :=
  let lines := ls.toList
  [26049,27268,27304,18819,19058,20643,20665,20680].all
    (fun first => (CliFix04.checkedCode lines first).isSome) && promotions04 ls

structure Image04 (cli : String) where
  program : Program04
  selected : candidate04 (rows cli).toArray = some program
  bound : imageBound04 (rows cli).toArray = true
  exactCode : program = canonical04

def decode04 (cli : String) : Option (Image04 cli) :=
  if bound : imageBound04 (rows cli).toArray then
    match selected : candidate04 (rows cli).toArray with
    | some program =>
      if exactCode : program = canonical04 then some ⟨program,selected,bound,exactCode⟩ else none
    | none => none
  else none

variable {cli : String} {program : Program}

theorem decode_iff :
    decode cli = some program ↔
      candidate (rows cli).toArray = some program ∧ program = canonical ∧
      promotions (rows cli).toArray = true ∧ ∀ b ∈ selected, Bound b (rows cli) := by
  unfold decode
  dsimp only
  cases h : candidate (rows cli).toArray with
  | none => simp
  | some p =>
    simp only [List.all_eq_true,PublicPin.Body.check_iff,Option.some.injEq]
    split
    · rename_i ok
      simp only [List.all_eq_true,PublicPin.Body.check_iff] at ok
      exact ⟨fun e => ⟨Option.some.inj e, Option.some.inj e ▸ ok⟩,
        fun e => congrArg some e.1⟩
    · rename_i no
      simp only [List.all_eq_true,PublicPin.Body.check_iff] at no
      constructor
      · intro h; contradiction
      · rintro ⟨rfl,ok⟩
        contradiction

theorem source_sites (ok : decode cli = some program) :
    ∀ b ∈ selected, b.codeAt (rows cli) = b.program :=
  fun b mem => ((decode_iff.mp ok).2.2.2 b mem).code

theorem reject_operand (edited : candidate (rows cli).toArray ≠ some canonical) :
    decode cli = none := by
  cases got : decode cli with
  | none => rfl
  | some p =>
    obtain ⟨read,rfl,_⟩ := decode_iff.mp got
    contradiction

/-- These are the four relation witness formats, including both
directions and the fallback for a non-standard tag. -/
theorem witness_literals :
    TextOut.Format.checks cli19536 14 "_22" ["shortest witness: ",""] ∧
    TextOut.Format.checks cli19536 17 "_30" ["witness in left only: ",""] ∧
    TextOut.Format.checks cli19536 27 "_42" ["witness in left only: ",""] ∧
    TextOut.Format.checks cli19536 30 "_50" ["witness in right only: ",""] ∧
    TextOut.Format.checks cli19536 34 "_61" ["distinguishing witness (","): ",""] ∧
    TextOut.Format.checks cli19536 37 "_69" ["witness in language: ",""] := by
  decide +kernel

/-! The report's Verdict::as_str value is supplied by the ordinary
analysis translation. There is no Match or Unsupported outcome here. -/

def flag (o : Options) : Nat → Option Bool
  | 6 => some o.json
  | 7 => some o.stats
  | _ => none

def target (c : TextCode) : Request → Nat
  | .empty _ => c.empty
  | .pair .overlap .. => c.overlap
  | .pair .inclusion .. => c.includes
  | .pair .equivalence .. => c.equivalent

def witnessLabel (c : TextCode) (x : Request) (relation : Option RelationTag) : Option String :=
  match target c x with
  | 10 => some c.formats.empty
  | 13 => some c.formats.overlap
  | 12 => some c.formats.includes
  | 11 =>
    let actual := (relation.map Rendering.tagName).getD "counterexample"
    let next := c.checkLeft.go (actual == c.left)
    let dest := if next = 23 then c.checkRight.go (actual == c.right) else next
    match dest with
    | 22 => some c.formats.left
    | 24 => some c.formats.right
    | 21 => some (c.formats.fallbackPre ++ actual ++ c.formats.fallbackPost)
    | _ => none
  | _ => none

theorem witness_label (x : Request) (tag : Option RelationTag) :
    witnessLabel canonical.text x tag = some (Rendering.witnessLine x tag) := by
  cases x with
  | empty => rfl
  | pair q _ _ =>
    cases q with
    | overlap | inclusion => rfl
    | equivalence =>
      cases tag with
      | none => rfl
      | some z => cases z <;> rfl

def witnessRows (c : TextCode) (x : Request) (out : BackendReport) : Option (List Text) :=
  let branchId := if out.witness.isSome then c.someWitness else c.absent
  match branchId with
  | 45 => some []
  | 5 => do
    let word ← out.witness
    let name ← witnessLabel c x out.relation
    return [lit name ++ quoted word]
  | _ => none

theorem witness_rows (x : Request) (out : BackendReport) :
    witnessRows canonical.text x out = some
      ((out.witness.map fun s => lit (Rendering.witnessLine x out.relation) ++ quoted s).toList) := by
  unfold witnessRows
  cases h : out.witness with
  | none => rfl
  | some s =>
    change (witnessLabel canonical.text x out.relation).bind _ = _
    rw [witness_label]
    rfl

def diagnosticRows (c : TextCode) (x : Request) (out : BackendReport) : List Text :=
  if out.verdict.isNone && c.diagnostic == 47 then
    [layout c.formats.reason [lit (Rendering.diagnostic x out).2]]
  else []

def stateRow (c : TextCode) (s : Settings) (b : Prepared) (out : BackendReport) : Text :=
  let sizes := Rendering.sizes b
  layout c.formats.states
    [lit (toString sizes.1),lit ((sizes.2.map toString).getD c.formats.dash),lit (toString out.nodes),
     lit (toString s.cap),lit (toString out.transitions),lit (toString s.timeout)]

theorem state_row (s : Settings) (b : Prepared) (out : BackendReport) :
    stateRow canonical.text s b out ++ ['\n'] = Rendering.statistics s b out := by
  simp only [stateRow,canonical,layout,pinnedDraft,Rendering.statistics,lit,String.toList_append,
    List.append_assoc]
  rfl

def footer (c : TextCode) (stats unknown : Bool) : Option Bool :=
  let next := c.stats.go stats
  let dest := if next = 80 then c.unknown.go unknown else next
  match dest with
  | 82 => some true
  | 112 => some false
  | _ => none

theorem footer_exact (stats unknown : Bool) :
    footer canonical.text stats unknown = some (stats || unknown) := by
  cases stats <;> cases unknown <;> rfl

def printRows (xs : List Text) := joinDraft (xs ++ [[]])

theorem print_rows (xs : List Text) :
    printRows xs = xs.flatMap (· ++ ['\n']) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, ← ih]
    cases xs <;> simp [printRows,joinDraft,List.append_assoc]

def draft (c : TextCode) (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (stats : Bool) : Option Text := do
  let lines := [lit (Rendering.verdict out.verdict)]
  let witness ← witnessRows c x out
  let pre := lines ++ witness ++ diagnosticRows c x out
  let verbose ← footer c stats out.verdict.isNone
  return printRows (if verbose then pre ++ [stateRow c s b out,lit c.placeholder] else pre)

def before (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) (stats : Bool) :=
  if stats || out.verdict.isNone then
    (Rendering.heading x out ++ Rendering.statistics s b out) ++ (MatchText.slot ++ ['\n'])
  else Rendering.heading x out

theorem diagnostic_rows (x : Request) (out : BackendReport) :
    (diagnosticRows canonical.text x out).flatMap (· ++ ['\n']) =
      if out.verdict.isNone then lit ("reason: " ++ (Rendering.diagnostic x out).2 ++ "\n") else [] := by
  unfold diagnosticRows
  cases out.verdict.isNone
  · rfl
  · simp only [canonical,pinnedDraft,layout,beq_self_eq_true,Bool.and_self,↓reduceIte,
      List.flatMap_cons,List.flatMap_nil,lit,String.toList_append,List.append_nil,
      String.toList_empty,List.append_assoc]
    rfl

theorem heading_rows (x : Request) (out : BackendReport) :
    printRows ([lit (Rendering.verdict out.verdict)] ++
      (out.witness.map fun s => lit (Rendering.witnessLine x out.relation) ++ quoted s).toList ++
       diagnosticRows canonical.text x out) = Rendering.heading x out := by
  simp only [print_rows,List.flatMap_append,diagnostic_rows,Rendering.heading]
  cases out.witness <;> simp [List.append_assoc]

theorem draft_exact (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) (stats : Bool) :
    draft canonical.text x s b out stats = some (before x s b out stats) := by
  simp only [draft,witness_rows,footer_exact,Bind.bind,Option.bind_some,pure]
  unfold before
  split
  · have h := heading_rows x out
    rw [print_rows] at h
    rw [print_rows,List.flatMap_append,h,List.flatMap_cons,state_row,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
    rfl
  · rw [heading_rows]

/-! The helper in run's text branch is called even without stats. Its
search for the last occurrence is over the complete UTF-8 draft. -/
def finishText (c : TextCode) (d : Text) (ph : Phases) (ms full : Nat) : Option ByteArray :=
  let x := utf d
  let p := utf (lit c.placeholder)
  let line : MatchRelA4CliTiming.TimingLine := ⟨c.formats.timer,c.formats.trailing⟩
  let r := utf (line.render (timingInputs ph ms full))
  if c.backwards then MatchBytes.patchBytes x p r
  else match JsonOut.find x p with
    | none => some x
    | some i => MatchBytes.replaceRange x r i (i+p.size)

theorem text_finish (d : Text) (ph : Phases) (ms : Nat) :
    finishText canonical.text d ph ms (sum ph ms) = some (utf (MatchText.finishText ph ms d)) := by
  change MatchBytes.patchBytes (utf d) (utf MatchText.slot)
    (utf (pinnedTimingLine.render (timingInputs ph ms (sum ph ms)))) = _
  rw [MatchRelA4CliTiming.pinned_timing_line_exact]
  simp only [JsonOut.utf_eq]
  exact MatchBytes.refined _ _ _ MatchText.slot_ne

def suffix (lf : Bool) (bytes : ByteArray) := if lf then bytes ++ utf ['\n'] else bytes

def textCall (c : TextCode) (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (full : Nat) : Option ByteArray := do
  let stats ← flag o c.flag
  let d ← draft c x s b out stats
  let bytes ← finishText c d o.phases o.rendering full
  return suffix c.lineFeed bytes

theorem text_call (o : Options) (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) :
    textCall canonical.text o x s b out (sum o.phases o.rendering) =
      some (utf (Rendering.text x s b out o.stats o.phases o.rendering)) := by
  have sel : flag o canonical.text.flag = some o.stats := rfl
  simp only [textCall,sel,Bind.bind,Option.bind_some,draft_exact,text_finish]
  rfl

def shows04 (p : Program04) (stats unknown : Bool) : Option Bool :=
  match p.showSwitch.go stats with
  | 1 => some true
  | 2 => some unknown
  | _ => none

/-- The timing line is appended only when the verified statistics path is
taken. The quoted witness and diagnostic text are never scanned for a marker. -/
def textCall04 (p : Program04) (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (full : Nat) : Option ByteArray := do
  let stats ← flag o p.text.flag
  let witness ← witnessRows p.text x out
  let pre := [lit (Rendering.verdict out.verdict)] ++ witness ++ diagnosticRows p.text x out
  let verbose ← shows04 p stats out.verdict.isNone
  let line : MatchRelA4CliTiming.TimingLine := ⟨p.text.formats.timer,p.text.formats.trailing⟩
  let timing := line.render (timingInputs o.phases o.rendering full)
  let frame ← match p.text.stats.go verbose, p.append.go verbose with
    | 81,116 => some (printRows (pre ++ [stateRow p.text s b out,timing]))
    | 109,121 => some (printRows pre)
    | _,_ => none
  return suffix p.text.lineFeed (utf frame)

theorem text_call04 (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) :
    textCall04 canonical04 o x s b out (sum o.phases o.rendering) =
      some (utf (if !o.stats && out.verdict.isSome then Rendering.heading x out
        else Rendering.text x s b out o.stats o.phases o.rendering)) := by
  let verbose := o.stats || out.verdict.isNone
  let pre := [lit (Rendering.verdict out.verdict)] ++
    (out.witness.map fun word => lit (Rendering.witnessLine x out.relation) ++ quoted word).toList ++
    diagnosticRows canonical.text x out
  have head : printRows pre = Rendering.heading x out := heading_rows x out
  have finish :
      printRows (pre ++ [stateRow canonical.text s b out, MatchText.timing o.phases o.rendering]) =
        (Rendering.heading x out ++ Rendering.statistics s b out) ++
          (MatchText.timing o.phases o.rendering ++ ['\n']) := by
    rw [print_rows, List.flatMap_append, ← print_rows, head]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,← state_row s b out]
  have selector : flag o canonical04.text.flag = some o.stats := rfl
  have witness : witnessRows canonical04.text x out = witnessRows canonical.text x out := rfl
  have diagnostic : diagnosticRows canonical04.text x out = diagnosticRows canonical.text x out := rfl
  have states : stateRow canonical04.text s b out = stateRow canonical.text s b out := rfl
  have time : (⟨canonical04.text.formats.timer,canonical04.text.formats.trailing⟩ :
      MatchRelA4CliTiming.TimingLine).render
      (timingInputs o.phases o.rendering (sum o.phases o.rendering)) =
      MatchText.timing o.phases o.rendering :=
    MatchRelA4CliTiming.pinned_timing_line_exact ..
  have showStats : shows04 canonical04 o.stats out.verdict.isNone = some verbose := by
    cases stat : o.stats <;> simp [shows04,canonical04,Branch.go,stat,verbose]
  have compact : (!o.stats && out.verdict.isSome) = !verbose := by
    cases stat : o.stats <;> cases answer : out.verdict <;> simp [stat,answer,verbose]
  simp only [textCall04,selector,Bind.bind,Option.bind_some,witness,witness_rows,diagnostic,
    showStats,states,time,compact]
  cases shows : verbose
  · change some (utf (printRows pre)) = some (utf (Rendering.heading x out))
    rw [head]
  · have detailed := Rendering.detailed x s b out o.stats o.phases o.rendering shows
    change some (utf (printRows (pre ++ [stateRow canonical.text s b out,
      MatchText.timing o.phases o.rendering]))) =
      some (utf (Rendering.text x s b out o.stats o.phases o.rendering))
    rw [finish,detailed]

/-! Timings fields 5 and 6 are read after refresh. The old operands
are the saved locals, and the second call reads the result of the first. -/
open MatchJSON (assembled marker dec gap total semantics)

def edit (c : JsonCode) (step : Patch) (cont old prior ms full : Nat)
    (bytes : ByteArray) : Option ByteArray := do
  guard (step.success = cont ∧ c.forward)
  let index ← match step.saved with
    | 135 => some c.saved135
    | 136 => some c.saved136
    | _ => none
  let prev ← match index with
    | 5 => some old
    | 6 => some prior
    | _ => none
  let next ← match step.current with
    | 5 => some ms
    | 6 => some full
    | _ => none
  let .ok y ← JsonOut.edit step.field prev next bytes | none
  return y

theorem rendering_edit (head : MatchJSON.Fragment) (tail : Text) (old prior ms full : Nat) :
    edit canonical.json canonical.json.first 100 old prior ms full
      (utf (assembled head old prior tail)) = some (utf (assembled head ms prior tail)) := by
  have eq : JsonOut.edit "rendering_ms" old ms (utf (assembled head old prior tail)) =
      some (.ok (utf (assembled head ms prior tail))) :=
    JsonOut.edit_split _ _ _ head.text (gap ++ ((marker total ++ dec prior) ++ tail)) head.safe.1
  change (JsonOut.edit "rendering_ms" old ms (utf (assembled head old prior tail))).bind _ = _
  rw [eq]
  rfl

theorem total_edit (head : MatchJSON.Fragment) (tail : Text) (old prior ms full : Nat) :
    edit canonical.json canonical.json.second 104 old prior ms full
      (utf (assembled head ms prior tail)) = some (utf (assembled head ms full tail)) := by
  have eq : JsonOut.edit "total_ms" prior full (utf (assembled head ms prior tail)) =
      some (.ok (utf (assembled head ms full tail))) := by
    simp only [MatchJSON.separate_total]
    exact JsonOut.edit_split "total_ms" _ _ _ tail (MatchJSON.safe_to_total head ms)
  change (JsonOut.edit "total_ms" prior full (utf (assembled head ms prior tail))).bind _ = _
  rw [eq]
  rfl

def jsonCall (c : JsonCode) (head : MatchJSON.Fragment) (tail : Text)
    (old prior ms full : Nat) : Option ByteArray := do
  let input := utf (assembled head old prior tail)
  let a ← edit c c.first 100 old prior ms full input
  let b ← edit c c.second 104 old prior ms full a
  return suffix c.lineFeed b

theorem json_call (head : MatchJSON.Fragment) (tail : Text) (old prior ms full : Nat) :
    jsonCall canonical.json head tail old prior ms full =
      some (utf (assembled head ms full tail ++ ['\n'])) := by
  simp only [jsonCall,rendering_edit,Bind.bind,Option.bind_some,total_edit,JsonOut.utf_append]
  rfl

theorem json_rendered (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (old prior : Nat) :
    jsonCall canonical.json (Rendering.prefixJSON x s b out o.phases)
      ('\n' :: semantics.emit s.dotNewline) old prior o.rendering (sum o.phases o.rendering) =
      some (utf (Rendering.prettyJSON x s b out o.phases o.rendering)) := by
  rw [json_call,Rendering.prettyJSON,MatchJSON.line_end]
  simp only [assembled,List.append_assoc,List.cons_append]


open RegexSourceLanguage (Policy)

def call (program : Program) (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (old prior full : Nat) : Option ByteArray := do
  let json ← flag o program.selector
  match program.choose.go json with
  | 88 =>
    jsonCall program.json (Rendering.prefixJSON x s b out o.phases)
      ('\n' :: semantics.emit s.dotNewline) old prior o.rendering full
  | 109 => textCall program.text o x s b out full
  | _ => none

theorem call_exact (ok : program = canonical)
    (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (old prior : Nat) :
    call program o x s b out old prior (sum o.phases o.rendering) =
      some (Rendering.bytes x s b out o.json o.stats o.phases o.rendering) := by
  obtain rfl := ok
  have sel : flag o canonical.selector = some o.json := rfl
  simp only [call,sel,Bind.bind,Option.bind_some]
  cases h : o.json with
  | false => exact text_call o x s b out
  | true => exact json_rendered o x s b out old prior

def frameFrom (program : Program) (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old : Nat) : Option ByteArray :=
  call program opts x (Rendering.settings p cap deadline) b out old (sum opts.phases old)
    (sum opts.phases opts.rendering)

def frame (program : Program) (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) : Option ByteArray :=
  frameFrom program p cap deadline opts x b out 0

theorem frame_from_exact (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old : Nat) :
    frameFrom program p cap deadline opts x b out old =
      some (Publication.frame p cap deadline opts x b out) :=
  call_exact ok opts x _ b out old _

theorem frame_exact (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) :
    frame program p cap deadline opts x b out =
      some (Publication.frame p cap deadline opts x b out) :=
  frame_from_exact ok p cap deadline opts x b out 0

open MatchRelA4ReportLeaves (refreshTotal refresh_total_exact)

/-- Machine refresh in the final publication step. The supplied saved
fields of the initial Serde draft have already been captured. -/
def checkedFrame (program : Program) (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat) : Option ByteArray := do
  let full ← refreshTotal opts.phases opts.rendering prior
  call program opts x (Rendering.settings p cap deadline) b out old prior full

theorem checked_frame (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat) :
    checkedFrame program p cap deadline opts x b out old prior =
      if sum opts.phases opts.rendering < 2^128 then
        some (Publication.frame p cap deadline opts x b out) else none := by
  rw [checkedFrame,refresh_total_exact]
  split
  · exact call_exact ok opts x _ b out old prior
  · rfl

theorem checked_frame_exact (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat)
    (fits : sum opts.phases opts.rendering < 2^128) :
    checkedFrame program p cap deadline opts x b out old prior =
      some (Publication.frame p cap deadline opts x b out) := by
  rw [checked_frame ok,ite_eq_left fits]

/-! A compact text frame is not in general a faithful serialization
of the reported witness. This section characterizes the exact difference
for every direction, including a witness with escaped content. -/

open MatchText (Absent slot display)
open MatchJSON (clear clear_append)

theorem detailed_frame (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options) (x : Request) (b : Prepared)
    (out : BackendReport) (plain : opts.json = false) (detailed : opts.stats || out.verdict.isNone) :
    frame program p cap deadline opts x b out = some (utf
      ((Rendering.heading x out ++ Rendering.statistics (Rendering.settings p cap deadline) b out) ++
      (MatchText.timing opts.phases opts.rendering ++ ['\n']))) := by
  rw [frame_exact ok,Publication.frame,plain,← Rendering.detailed _ _ _ _ _ _ _ detailed]
  rfl

theorem compact_unchanged_iff (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport)
    (plain : opts.json = false) (concise : opts.stats = false) (done : out.verdict.isSome = true) :
    frame program p cap deadline opts x b out = some (utf (Rendering.heading x out)) ↔
      Absent slot (Rendering.heading x out) := by
  rw [frame_exact ok,Publication.frame,plain,concise,Option.some.injEq]
  change utf (Rendering.text x (Rendering.settings p cap deadline) b out false
    opts.phases opts.rendering) = _ ↔ _
  rw [MatchCLI.utf_inj,Rendering.compact _ _ _ _ _ _ done]

def lead (x : Request) (out : BackendReport) : Text :=
  lit (Rendering.verdict out.verdict) ++ ['\n'] ++ lit (Rendering.witnessLine x out.relation)

theorem label_clear (x : Request) (tag : Option RelationTag) :
    clear slot (lit (Rendering.witnessLine x tag)) = true := by
  cases x with
  | empty => (dsimp only [Rendering.witnessLine,Rendering.tagName,Option.map,Option.getD]; decide +kernel)
  | pair q _ _ =>
    cases q with
    | overlap | inclusion => (dsimp only [Rendering.witnessLine,Rendering.tagName,Option.map,Option.getD]; decide +kernel)
    | equivalence =>
      cases tag with
      | none => (dsimp only [Rendering.witnessLine,Rendering.tagName,Option.map,Option.getD]; decide +kernel)
      | some t => cases t <;> (dsimp only [Rendering.witnessLine,Rendering.tagName,Option.map,Option.getD]; decide +kernel)

theorem lead_clear (x : Request) (out : BackendReport) : clear slot (lead x out) = true := by
  apply clear_append _ (label_clear _ _)
  cases out.verdict with
  | none => decide +kernel
  | some v => cases v <;> decide +kernel

def witnessHeading (x : Request) (out : BackendReport) (word : String) :=
  lead x out ++ (quoted word ++ ['\n'])

theorem intended_heading (x : Request) (out : BackendReport) (word : String)
    (done : out.verdict.isSome = true) (found : out.witness = some word) :
    Rendering.heading x out = witnessHeading x out word := by
  have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
  simp only [Rendering.heading,known,found,Bool.false_eq_true,↓reduceIte,List.append_nil,
    witnessHeading,lead,List.append_assoc]

theorem heading_injective (x : Request) (out : BackendReport) (u v : String) :
    witnessHeading x out u = witnessHeading x out v ↔ u = v := by
  simp only [witnessHeading,List.append_cancel_left_eq,List.append_cancel_right_eq]
  exact ⟨MatchJSON.quoted_injective,congrArg quoted⟩

theorem compact_witness_bytes (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (word : String)
    (plain : opts.json = false) (concise : opts.stats = false)
    (done : out.verdict.isSome = true) (found : out.witness = some word) :
    frame program p cap deadline opts x b out =
      some (utf (witnessHeading x out (display opts.phases opts.rendering word))) := by
  have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
  rw [frame_exact ok,Publication.frame,plain,concise]
  change some (utf (Rendering.text x (Rendering.settings p cap deadline) b out false
    opts.phases opts.rendering)) = _
  simp only [Rendering.text,known,Bool.or_self,Bool.false_eq_true,↓reduceIte,
    intended_heading x out word done found,witnessHeading,MatchText.finishText,
    MatchText.skip_replace (lead_clear _ _),MatchText.replace_end MatchText.slot_ne MatchText.no_lf]
  rw [← MatchText.finishText,MatchText.finish_quoted]

/-- Exact fidelity criterion expressed on the original witness, before
quoting, formatting and UTF-8 encoding. -/
theorem compact_witness_iff (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (word : String)
    (plain : opts.json = false) (concise : opts.stats = false)
    (done : out.verdict.isSome = true) (found : out.witness = some word) :
    frame program p cap deadline opts x b out = some (utf (Rendering.heading x out)) ↔
      Absent slot word.toList := by
  rw [compact_witness_bytes ok _ _ _ _ _ _ _ _ plain concise done found,
    intended_heading x out word done found,Option.some.injEq,MatchCLI.utf_inj,
    heading_injective,MatchText.display_iff]

theorem compact_no_witness (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport)
    (plain : opts.json = false) (concise : opts.stats = false)
    (done : out.verdict.isSome = true) (absent : out.witness = none) :
    frame program p cap deadline opts x b out = some (utf (Rendering.heading x out)) := by
  apply (compact_unchanged_iff ok _ _ _ _ _ _ _ plain concise done).mpr
  apply MatchText.clear_absent MatchText.slot_ne
  have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
  simp only [Rendering.heading,known,absent,Bool.false_eq_true,↓reduceIte,List.append_nil]
  cases out.verdict with
  | none => decide +kernel
  | some v => cases v <;> decide +kernel

/-- The JSON value field contains the full Serde-quoted word after both
numeric edits, including words with the text-mode placeholder. -/
theorem json_witness_bytes (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (word : String)
    (json : opts.json = true) (found : out.witness = some word) :
    ∃ pre post : Text, frame program p cap deadline opts x b out =
      some (utf (pre ++ (lit "\n  \"witness\": {\n    \"value\": " ++ (quoted word ++ post)))) := by
  rw [frame_exact ok,Publication.frame,json]
  change ∃ pre post : Text,
    some (utf (Rendering.prettyJSON x (Rendering.settings p cap deadline) b out
      opts.phases opts.rendering)) = _
  have witness : ∃ tail : Text, (Rendering.witnessFields out).text =
      lit "\n  \"witness\": {\n    \"value\": " ++ (quoted word ++ tail) := by
    simp only [Rendering.witnessFields,found,Rendering.join,MatchJSON.cat,
      MatchJSON.stringField,MatchJSON.fixed,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,h⟩ := witness
  refine ⟨Rendering.lead.text ++ quoted (Rendering.name x) ++ lit ",\n  \"verdict\": " ++
    quoted (Rendering.verdict out.verdict) ++ [','], ?_⟩
  simp only [Rendering.prettyJSON,assembled,Rendering.prefixJSON,Rendering.join,MatchJSON.cat,
    MatchJSON.stringField,MatchJSON.fixed,h,List.append_assoc]
  exact ⟨_,rfl⟩

def sentinel := "__REGEXREL_TIMING_LINE__"

def literal : Request := .empty sentinel

def sample : BackendReport := ⟨.decided,some false,some sentinel,some .accepted,25,24⟩

theorem sample_heading :
    Rendering.heading literal sample = lit "NO\nwitness in language: \"__REGEXREL_TIMING_LINE__\"\n" := by
  decide +kernel

theorem compact_collision (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options) (b : Prepared)
    (plain : opts.json = false) (concise : opts.stats = false) :
    frame program p cap deadline opts literal b sample ≠ some (utf (Rendering.heading literal sample)) := by
  rw [ne_eq,compact_witness_iff ok p cap deadline opts literal b sample sentinel plain concise rfl rfl]
  exact fun absent => absent [] [] rfl

theorem compact_collision_bytes (ok : program = canonical)
    (p : Policy) (cap deadline : Nat) (opts : Options) (b : Prepared)
    (plain : opts.json = false) (concise : opts.stats = false) :
    frame program p cap deadline opts literal b sample =
      some (utf (lit "NO\nwitness in language: \"" ++
        (MatchText.timing opts.phases opts.rendering ++ ['"', '\n']))) := by
  rw [frame_exact ok,Publication.frame,plain,concise]
  change some (utf (MatchText.finishText opts.phases opts.rendering
    (lit "NO\nwitness in language: \"" ++ (slot ++ ['"', '\n'])))) = _
  have atEnd : MatchText.locate slot (slot ++ ['"', '\n']) = some ([],['"', '\n']) := by
    decide +kernel
  simp only [MatchText.finishText,MatchText.replaceLast,MatchText.lift_hit atEnd,List.append_nil]

end RegexRel.SourceRelation.Checked.RenderSites
