module

public import RegexRel.SourceRelation.Checked.CommandReport
public import RegexRel.SourceRelation.Checked.RenderDerive
public import RegexRel.SourceRelation.Checked.TimedJsonRefresh

/-! The in-place JSON edits use the numeric spans of a single pretty draft.
User strings are quoted before the byte search, including nested diagnostics. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open MatchJSON (Text Clean lit quoted number fixed cat assembled gap marker rendering total dec sum)
open MatchCLI (utf)
open SourceMatch

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem apart_final {p xs : Text} {a b : Char} (ha : a ∉ p) (hb : b ∉ p) :
    MatchJSON.apart p (xs ++ [a]) = MatchJSON.apart p (xs ++ [b]) := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons c cs =>
      have na : c ≠ a := fun e => ha (e ▸ List.mem_cons_self)
      have nb : c ≠ b := fun e => hb (e ▸ List.mem_cons_self)
      simp [MatchJSON.apart, na, nb]
  | cons c cs ih =>
    cases p with
    | nil => rfl
    | cons d ds =>
      simp only [List.cons_append, MatchJSON.apart]
      split
      · exact ih (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h))
      · rfl

private theorem clear_final {p xs : Text} {a b : Char} (ha : a ∉ p) (hb : b ∉ p) :
    MatchJSON.clear p (xs ++ [a]) = MatchJSON.clear p (xs ++ [b]) := by
  induction xs with
  | nil =>
    change (MatchJSON.apart p ([] ++ [a]) && true) = (MatchJSON.apart p ([] ++ [b]) && true)
    rw [apart_final ha hb]
  | cons c cs ih =>
    change (MatchJSON.apart p ((c :: cs) ++ [a]) && MatchJSON.clear p (cs ++ [a])) =
      (MatchJSON.apart p ((c :: cs) ++ [b]) && MatchJSON.clear p (cs ++ [b]))
    rw [apart_final ha hb, ih]

def jsonStringLine (s : String) : MatchJSON.Fragment :=
  ⟨quoted s ++ ['\n'], by
    unfold Clean
    constructor
    · rw [← clear_final (a := ',') (by decide +kernel) (by decide +kernel)]
      exact (MatchJSON.stringField s).safe.1
    · rw [← clear_final (a := ',') (by decide +kernel) (by decide +kernel)]
      exact (MatchJSON.stringField s).safe.2⟩

def jsonOptional (f : α → MatchJSON.Fragment) (x : Option α) : MatchJSON.Fragment :=
  (x.map f).getD (fixed "" (by decide +kernel))

def jsonArrayRows : List String → MatchJSON.Fragment
  | [] => fixed "" (by decide +kernel)
  | [s] => cat (fixed "      " (by decide +kernel)) (jsonStringLine s)
  | s :: next :: rest => Rendering.join [fixed "      " (by decide +kernel),
      MatchJSON.stringField s, fixed "\n" (by decide +kernel), jsonArrayRows (next :: rest)]

def jsonAssumptions (xs : List String) : MatchJSON.Fragment :=
  match xs with
  | [] => fixed "    \"assumptions\": []\n" (by decide +kernel)
  | x :: rest =>
    Rendering.join [fixed "    \"assumptions\": [\n" (by decide +kernel),
      jsonArrayRows (x :: rest), fixed "    ]\n" (by decide +kernel)]

def jsonWitness (w : MatchReport.Evidence) : MatchJSON.Fragment :=
  Rendering.join [
    fixed "\n  \"witness\": {\n    \"value\": " (by decide +kernel), MatchJSON.stringField w.value,
    fixed "\n    \"relation\": " (by decide +kernel), MatchJSON.stringField w.relation,
    fixed "\n    \"codepoints\": " (by decide +kernel), number w.codepoints,
    fixed "\n  }," (by decide +kernel)]

def jsonDiagnosticError (e : MatchRelA4Unsupported.FrontendError) : MatchJSON.Fragment :=
  Rendering.join [
    fixed "    \"error\": {\n      \"kind\": " (by decide +kernel), MatchJSON.stringField e.kind.label,
    fixed "\n      \"message\": " (by decide +kernel), MatchJSON.stringField e.message,
    fixed "\n      \"span_start\": " (by decide +kernel), number e.location.start,
    fixed ",\n      \"span_end\": " (by decide +kernel), number e.location.stop,
    fixed ",\n      \"hint\": " (by decide +kernel),
    (e.hint.map jsonStringLine).getD (fixed "null\n" (by decide +kernel)),
    fixed "    },\n" (by decide +kernel)]

def jsonHead (r : RenderReport) : MatchJSON.Fragment :=
  let f := r.fields
  Rendering.join [
    fixed "{\n  \"schema_version\": " (by decide +kernel), MatchJSON.stringField f.schema,
    fixed "\n  \"tool_version\": " (by decide +kernel), MatchJSON.stringField f.tool,
    fixed "\n  \"backend\": {\n    \"name\": " (by decide +kernel), MatchJSON.stringField f.backend.name,
    fixed "\n    \"version\": " (by decide +kernel), MatchJSON.stringField f.backend.version,
    fixed "\n    \"orientation\": " (by decide +kernel), jsonStringLine f.backend.orientation,
    fixed "  },\n  \"query\": " (by decide +kernel), MatchJSON.stringField f.query,
    fixed "\n  \"verdict\": " (by decide +kernel),
    MatchJSON.stringField (RenderDerive.verdictName f.verdict),
    jsonOptional jsonWitness f.witness,
    fixed "\n  \"diagnostic\": {\n    \"id\": " (by decide +kernel), MatchJSON.stringField f.diagnostic.1,
    fixed "\n    \"message\": " (by decide +kernel), MatchJSON.stringField f.diagnostic.2,
    fixed "\n" (by decide +kernel),
    jsonOptional (fun input => Rendering.join [
      fixed "    \"input\": " (by decide +kernel), MatchJSON.stringField input,
      fixed "\n" (by decide +kernel)]) r.input,
    jsonOptional jsonDiagnosticError r.error,
    jsonAssumptions f.assumptions,
    fixed "  },\n  \"statistics\": {\n    \"left_nfa_states\": " (by decide +kernel),
    number f.counts.1, fixed "," (by decide +kernel), Rendering.secondCount f.counts.2.1,
    ⟨MatchJSON.visits.emit f.counts.2.2.1, MatchJSON.visits_clean _⟩,
    ⟨MatchJSON.moves.emit f.counts.2.2.2, MatchJSON.moves_clean _⟩,
    ⟨MatchJSON.copied.emit f.limits, MatchJSON.copied_clean
      ⟨f.limits.2.2, f.limits.1, f.limits.2.1, 0, false⟩⟩,
    ⟨MatchJSON.times.emit r.phases, MatchJSON.times_clean _⟩,
    fixed "\n      " (by decide +kernel)]

def jsonTail (r : RenderReport) : Text :=
  let f := r.fields
  lit "\n    }\n  },\n  \"semantics\": {\n    \"match_mode\": " ++ quoted f.semantics.1 ++
    lit ",\n    \"witness_order\": " ++ quoted f.backend.witnessOrder ++
    lit ",\n    \"shorthand_classes\": " ++ quoted f.semantics.2.1 ++
    lit ",\n    \"dot_matches_newline\": " ++ MatchJSON.flag.emit f.semantics.2.2.1 ++
    lit ",\n    \"bounded\": " ++ MatchJSON.flag.emit f.semantics.2.2.2 ++ lit "\n  }\n}"

def jsonDraft (r : RenderReport) (elapsed full : Nat) : Text :=
  assembled (jsonHead r) elapsed full (jsonTail r)

def jsonOutput (r : RenderReport) (elapsed : Nat) : Text :=
  jsonDraft r elapsed (sum r.phases elapsed) ++ ['\n']

end RegexRel.SourceRelation.Checked.Command42
