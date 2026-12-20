module

public import RegexRel.SourceMatch.TextOutDiagnostics
public import RegexRel.SourceMatch.ProcessPin

/-! Re-encode the bounded ASCII layout fragments as rustc's byte
templates, then compare the generated constant assignments with their
MIR statements. The pattern covers short literals and default positional
Display only. The library's Arguments, Display, Debug and allocator
implementations remain service assumptions. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut.Format
open PublicPin (Body Bound cli16620 cli19168 cli19482 cli16388)
open ProcessPin (cli19058 cli19536 cli20643 cli20680)
open MatchRelA4CliDraft (pinnedDraft DraftImage)
open MatchRelA4CliTiming (pinnedTimingLine)
open MatchRelG3CliControl (captured)

def digit (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def byte (n : Nat) : List Char :=
  if n == 9 then "\\t".toList
  else if n == 10 then "\\n".toList
  else if n == 13 then "\\r".toList
  else ['\\','x',digit (n / 16),digit (n % 16)]

def literal (s : String) : List Char :=
  if s.toList == [] then [] else byte s.toList.length ++
    s.toList.flatMap fun c => if c == '\n' then ['\\','n'] else [c]

def constant (dest : String) (parts : List String) : List Char :=
  dest.toList ++ " = const b\"".toList ++
    List.intercalate "\\xc0".toList (parts.map literal) ++ "\\x00\";".toList

def atBlock (b : Body) (bb index : Nat) : Option String :=
  b.blocks[bb]?.bind fun blk => blk.statements[index]?

def supported (s : String) : Bool :=
  s.toList.length < 32 && s.toList.all fun c =>
    c == '\n' || (32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\')

def checks (b : Body) (bb : Nat) (dest : String) (parts : List String) : Bool :=
  parts.all supported && (atBlock b bb 1).map String.toList == some (constant dest parts)

def textChecks (image : DraftImage) : Bool :=
  checks cli19536 40 "_77" image.witness &&
  checks cli19536 56 "_100" image.reason &&
  checks cli19536 62 "_114" image.input &&
  checks cli19536 69 "_130" image.location &&
  checks cli19536 75 "_144" image.hint &&
  checks cli19536 90 "_171" image.states

def errorChecks : Bool :=
  checks cli19168 10 "_19" [captured.inputLead, captured.inputLocation,
    captured.rangeSeparator, captured.messageSeparator, ""] &&
  checks cli19168 15 "_34" [captured.hintLead, ""] &&
  checks cli19168 30 "_54" [captured.internalLead, captured.reproduceLead, captured.internalTrailer] &&
  checks cli19482 1 "_9" ["", ""] &&
  checks cli16388 12 "_21" ["", captured.errorNewline] &&
  checks cli16388 19 "_35" ["", captured.errorNewline]

def timingChecks : Bool :=
  checks cli19058 7 "_20" (pinnedTimingLine.parts.map Prod.fst ++ [pinnedTimingLine.trailing]) &&
  pinnedTimingLine.parts.map Prod.snd == List.range 7 &&
  checks cli16620 124 "_206" ["", ""]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem text_constants : textChecks pinnedDraft = true := by decide +kernel

theorem error_constants : errorChecks = true := by decide +kernel

theorem timing_constants : timingChecks = true := by decide +kernel

theorem bad_witness_rejected : textChecks MatchRelA4CliDraft.badWitnessDraft = false := by
  decide +kernel

theorem missing_newline_rejected : checks cli16388 19 "_35" ["", ""] = false := by
  decide +kernel

theorem service_constants :
    atBlock cli20643 0 0 = some "_3 = const \"<invalid>\";" ∧
    atBlock cli20680 0 0 = some "_2 = const \"-\";" ∧
    atBlock cli19536 115 0 = some "_210 = const \"\\n\";" ∧
    atBlock cli19168 26 0 = some "_44 = const \" \";" := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Recover *one* UTF-8 MIR image containing the renderer, the timing
formatter, the two closures used on fallback, the error formatter,
its Debug closure and the entry point containing the stderr writes. -/
theorem sites {f : ProcessPin.Files} {p} (ok : ProcessPin.load f = some p) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      (∀ b ∈ [cli16620, cli19536, cli19058, cli20643, cli20680, cli19168, cli19482, cli16388],
        Bound b (Artifact.rows text)) ∧
      textChecks pinnedDraft && errorChecks && timingChecks := by
  obtain ⟨text,eq,all⟩ := ProcessPin.cli_bound ok
  refine ⟨text,eq,?_,by rw [text_constants, error_constants, timing_constants]; rfl⟩
  intro b mem
  apply all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h <;> subst b
  · exact List.mem_append.mpr (.inl (List.mem_of_getElem?
      (show PublicPin.cliBodies[2]? = some cli16620 from rfl)))
  · exact List.mem_append.mpr (.inr (List.mem_of_getElem?
      (show ProcessPin.cliBodies[101]? = some cli19536 from rfl)))
  · exact List.mem_append.mpr (.inr (List.mem_of_getElem?
      (show ProcessPin.cliBodies[100]? = some cli19058 from rfl)))
  · exact List.mem_append.mpr (.inr (List.mem_of_getElem?
      (show ProcessPin.cliBodies[105]? = some cli20643 from rfl)))
  · exact List.mem_append.mpr (.inr (List.mem_of_getElem?
      (show ProcessPin.cliBodies[107]? = some cli20680 from rfl)))
  · exact List.mem_append.mpr (.inl (List.mem_of_getElem?
      (show PublicPin.cliBodies[18]? = some cli19168 from rfl)))
  · exact List.mem_append.mpr (.inl (List.mem_of_getElem?
      (show PublicPin.cliBodies[19]? = some cli19482 from rfl)))
  · exact List.mem_append.mpr (.inl (List.mem_of_getElem?
      (show PublicPin.cliBodies[20]? = some cli16388 from rfl)))

end RegexRel.SourceMatch.TextOut.Format
