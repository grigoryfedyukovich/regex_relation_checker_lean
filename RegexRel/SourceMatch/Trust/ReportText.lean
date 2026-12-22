module

public import RegexRel.SourceMatch.ReportGetters
public import RegexRel.SourceMatch.Trust.PublicMatchOwnership

/-! Interpret the first-party Alphabet Debug callback in the report's
assumptions formatter. The delegated operations are writing the selected
text, formatting the already-projected fields and lowercasing the result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ReportText

open MatchJSON (Settings Measured)
open MatchRelA4BaseReport (Runtime AssumptionLine pinnedAssumptions runAssumptions)
open MatchRelG3RawNfa (NativeConfig)
open PublicPin (Block pin32523 pin16153)
open RustNfaArena (Nfa)

def readAlphabetArm (blocks : List Block) (i : Nat) : Option String := do
  let arm ← blocks[i]?
  let [stmt] := arm.statements | none
  guard (arm.terminator == "goto -> bb4;")
  between "_3 = const \"" "\";" stmt

structure Alphabet where
  ascii : String
  unicode : String
  deriving DecidableEq

def readAlphabet (blocks : List Block) : Option Alphabet := do
  let select ← blocks[0]?
  let .branch (.move 4) [(0,a),(1,u)] 1 ← decodeBranch select.terminator | none
  return ⟨← readAlphabetArm blocks a, ← readAlphabetArm blocks u⟩

def expected : Alphabet := ⟨"Ascii", "Unicode"⟩

theorem decoded_alphabet : readAlphabet pin32523.blocks = some expected := by
  decide +kernel

structure Certificate (mir : String) where
  alphabet : Alphabet
  fmtBody : PublicPin.Bound pin32523 (Artifact.rows mir)
  assumptionBody : PublicPin.Bound pin16153 (Artifact.rows mir)
  read : readAlphabet pin32523.blocks = some alphabet

def certify (mir : String) : Option (Certificate mir) := do
  let rows := Artifact.rows mir
  if fmt : pin32523.check rows = true then
    if assumptions : pin16153.check rows = true then
      match read : readAlphabet pin32523.blocks with
      | none => none
      | some alphabet => some ⟨alphabet, PublicPin.Body.check_iff.mp fmt,
        PublicPin.Body.check_iff.mp assumptions, read⟩
    else none
  else none

def alphabetAssumption (a : Alphabet) (cfg : Settings) : String :=
  ("alphabet mode is " ++ (if cfg.ascii then a.ascii else a.unicode)).toLower

theorem alphabet_exact {mir : String} (c : Certificate mir) (cfg : Settings) :
    (runAssumptions pinnedAssumptions cfg)[1]? = some (alphabetAssumption c.alphabet cfg) := by
  have code := Option.some.inj (c.read.symm.trans decoded_alphabet)
  rw [code]
  cases cfg with
  | mk ascii cap timeout repeatBound dot =>
    cases ascii
    · change some "alphabet mode is unicode" = some "alphabet mode is Unicode".toLower
      rw [Option.some.injEq, ← String.toList_inj, String.toLower, String.toList_map]
      decide +kernel
    · change some "alphabet mode is ascii" = some "alphabet mode is Ascii".toLower
      rw [Option.some.injEq, ← String.toList_inj, String.toLower, String.toList_map]
      decide +kernel

def assumptions (a : Alphabet) (cfg : Settings) : List String :=
  (runAssumptions pinnedAssumptions cfg).set 1 (alphabetAssumption a cfg)

theorem assumptions_exact {mir : String} (c : Certificate mir) (cfg : Settings) :
    assumptions c.alphabet cfg = runAssumptions pinnedAssumptions cfg := by
  unfold assumptions
  obtain ⟨inside, got⟩ := List.getElem?_eq_some_iff.mp (alphabet_exact c cfg)
  rw [← got]
  exact List.set_getElem_self inside

def runtime {mir : String} (c : Certificate mir) (cfg : NativeConfig) : Option Runtime := do
  let values ← Report.readRuntime cfg (Artifact.rows mir)
  return {values with assumptions := .strings (assumptions c.alphabet cfg.settings)}

theorem runtime_exact {mir : String} (c : Certificate mir)
    (image : PublicPin.Image mir.toUTF8 PublicPin.pinBodies) (cfg : NativeConfig) :
    runtime c cfg = some (MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward) := by
  rw [runtime, Report.metadata_from_mir image]
  simp only [bind, Option.bind_some, pure, assumptions_exact c, MatchRelA4BaseReport.pinned_assumptions_exact]
  rfl

def draft {mir : String} (c : Certificate mir) (p : PublicMatchOwnership.Program)
    (cfg : NativeConfig) (time : Measured) (g : Nfa) (subject : String)
    (backend : MatchRelC3Timed.BackendResult) : Option (MatchReport.Record × List (Option String)) := do
  let values ← runtime c cfg
  let witness ← MatchRelA4MatchReport.executeWitness MatchRelA4MatchReport.capturedReport backend.raw
  let args := Report.baseArgs cfg time g backend
  let report ← (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase values
    {args with witness}).bind (MatchRelA4BaseReport.project cfg.settings)
  PublicMatchOwnership.attach p subject report

theorem draft_exact {mir : String} (c : Certificate mir)
    (image : PublicPin.Image mir.toUTF8 PublicPin.pinBodies) (p : PublicMatchOwnership.Program)
    (cfg : NativeConfig) (time : Measured) (g : Nfa) (subject : String)
    (backend : MatchRelC3Timed.BackendResult) :
    draft c p cfg time g subject backend = PublicMatchOwnership.draft p cfg time g subject backend := by
  rw [draft, runtime_exact c image]
  rfl

end RegexRel.SourceMatch.Trust.ReportText
