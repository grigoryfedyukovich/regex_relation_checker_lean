module

public import RegexRel.MatchRelG3CliControlRender

/-!
Text branch of `run` and `render_text` on unary Match reports. The service
argument is the fallible serde string call. None at that call selects a
literal. None at the outer boundary means the refresh or splice failed.
The primitive Display, Vec and String operations assume sufficient memory.
The draft uses no observed render duration. Only the finalizer reads it.
-/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut

open MatchJSON (Text lit dec quoted sum Phases)
open MatchCLI (Reply Status Issue utf elapsed)
open MatchText (metrics)
open MatchRelA4CliDraft (pinnedDraft runDraft reportProjection layout joinDraft verdictIndex)
open MatchRelA4CliTiming (pinnedFinalizer pinnedTimingLine timingInputs)

abbrev Quote := String → Option Text

def successfulQuote : Quote := fun s => some (quoted s)

/-- Raw fields inspected by the Match arm. No right-hand graph or
orientation probe is present for the unary worker. -/
structure Fields where
  status : Status
  subject : Option String
  reason : String
  input : Option String
  issue : Option Issue
  counts : MatchText.Figures

def fields (r : Reply) : Fields :=
  let f := (metrics r).1
  match r with
  | .normal d =>
    match d.pre.d with
    | .yes s => ⟨.yes, some s, "", none, none, f⟩
    | .no s => ⟨.no, none, MatchReport.message .exhausted, some s, none, f⟩
    | .unknown limit =>
      ⟨.unknown, none, MatchReport.message (if limit then .limit else .timeout), none, none, f⟩
  | .declined e => ⟨.unsupported, none, e.issue.message, some "regex", some e.issue, f⟩

def escape (q : Quote) (s : String) : Text :=
  (q s).getD (lit "<invalid>")

def diagnostic (v : Status) : Bool :=
  v == .unknown || v == .unsupported || v == .no

theorem diagnostic_eq (v : Status) : diagnostic v = !(v == .yes) := by cases v <;> rfl

/-- The arguments of the six Display calls in render_text bb84–bb89.
The right-hand count is the absent branch from bb83. -/
def stateLine (f : MatchText.Figures) : Text :=
  layout pinnedDraft.states [dec f.counters.left, lit "-", dec f.counters.visited,
    dec f.cap, dec f.counters.generated, dec f.timeout]

def pushInput (ls : List Text) : Option String → List Text
  | none => ls
  | some s => ls ++ [layout pinnedDraft.input [lit s]]

def pushIssue (ls : List Text) : Option Issue → List Text
  | none => ls
  | some e =>
    let ls := ls ++ [layout pinnedDraft.location [dec e.loc.start, dec e.loc.stop]]
    ls ++ [layout pinnedDraft.hint [lit (MatchCLI.hint e.tip)]]

def pushDiagnostic (f : Fields) (ls : List Text) : List Text :=
  if diagnostic f.status then
    let ls := ls ++ [layout pinnedDraft.reason [lit f.reason]]
    pushIssue (pushInput ls f.input) f.issue
  else ls

/-- The Match query reaches bb9, skipping all binary witness formats.
A failed serde call still pushes a line. -/
def startLines (q : Quote) (f : Fields) : List Text :=
  let ls := [lit ((pinnedDraft.labels[verdictIndex f.status]?).getD "")]
  match f.subject with
  | none => ls
  | some s => ls ++ [layout pinnedDraft.witness [escape q s]]

def lines (q : Quote) (stats : Bool) (f : Fields) : List Text :=
  let ls := pushDiagnostic f (startLines q f)
  let ls := if stats || f.status == .unknown then
    let ls := ls ++ [stateLine f.counts]
    ls ++ [lit pinnedFinalizer.marker]
  else ls
  ls ++ [[]]

def draft (q : Quote) (stats : Bool) (r : Reply) := joinDraft (lines q stats (fields r))

def encoded (q : Quote) (f : Fields) : MatchRelA4CliDraft.DraftReport :=
  ⟨f.status, f.subject.map (escape q), lit f.reason, f.input, f.issue, f.counts, none⟩

theorem projection (r : Reply) : encoded successfulQuote (fields r) = reportProjection r := by
  cases r with
  | declined => rfl
  | normal d =>
    rcases d with ⟨⟨v, cfg, counts, t⟩, ms⟩
    cases v <;> rfl

theorem start_eq (q : Quote) (f : Fields) :
    startLines q f = [lit ((pinnedDraft.labels[verdictIndex f.status]?).getD "")] ++
      ((encoded q f).witness.map fun v => layout pinnedDraft.witness [v]).toList := by
  unfold startLines encoded
  cases f.subject <;> rfl

theorem push_eq (f : Fields) (ls : List Text) :
    pushDiagnostic f ls = ls ++ (if f.status == .yes then [] else
      [layout pinnedDraft.reason [lit f.reason]] ++
        (f.input.map fun s => layout pinnedDraft.input [lit s]).toList ++
        (f.issue.map fun e => [layout pinnedDraft.location [dec e.loc.start, dec e.loc.stop],
          layout pinnedDraft.hint [lit (MatchCLI.hint e.tip)]]).getD []) := by
  rw [pushDiagnostic, diagnostic_eq]
  cases h : f.status == .yes
  · cases f.input <;> cases f.issue <;>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, pushInput, pushIssue,
        Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
        Option.getD_none, Option.getD_some, List.append_assoc, List.append_nil, List.nil_append,
        List.cons_append]
  · simp

theorem lines_eq (q : Quote) (stats : Bool) (f : Fields) :
    joinDraft (lines q stats f) = runDraft pinnedDraft stats (encoded q f) := by
  unfold lines
  rw [push_eq, start_eq]
  have forced : pinnedDraft.forceUnknownStats = true := rfl
  simp only [runDraft, encoded, MatchRelA4CliDraft.draftStates, stateLine, forced,
    Bool.true_and]
  split <;> simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> rfl

theorem draft_exact (stats : Bool) (r : Reply) :
    draft successfulQuote stats r = MatchText.beforeTiming stats r := by
  rw [draft, lines_eq, projection, MatchRelA4CliDraft.pinned_match_draft_exact]

/-- run bb115–bb122. Build the replacement only on a hit. -/
def finish (d : Text) (p : Phases) (ms total : Nat) : Option ByteArray :=
  let bytes := utf d
  let marker := utf (lit pinnedFinalizer.marker)
  match MatchBytes.rfind bytes marker with
  | none => some bytes
  | some i =>
    let line := pinnedTimingLine.render (timingInputs p ms total)
    MatchBytes.replaceRange bytes (utf line) i (i + marker.size)

def run (q : Quote) (stats : Bool) (reply : Reply) (oldRendering : Nat) : Option ByteArray :=
  let d := draft q stats reply
  let (p,ms) := (metrics reply).2
  do
    let total ← MatchRelA4ReportLeaves.refreshTotal p ms (sum p oldRendering)
    finish d p ms total

theorem finish_exact (d : Text) (p : Phases) (ms total : Nat) :
    finish d p ms total =
      pinnedFinalizer.patch d (pinnedTimingLine.render (timingInputs p ms total)) := rfl

theorem run_control (q : Quote) (stats : Bool) (r : Reply) (old : Nat) :
    run q stats r old =
      MatchRelA4CliTiming.finalizeText pinnedFinalizer pinnedTimingLine (draft q stats r)
        (metrics r).2.1 (metrics r).2.2 (sum (metrics r).2.1 old) := rfl

theorem run_rendered (stats : Bool) (reply : Reply) (oldRendering : Nat) :
    run successfulQuote stats reply oldRendering =
      if elapsed (.result reply) < 2^128 then some (MatchText.bytes stats reply) else none := by
  rw [run_control, draft_exact, MatchRelA4CliTiming.pinned_text_output, MatchText.elapsed_metrics]

theorem run_exact (stats : Bool) (reply : Reply) (oldRendering : Nat) :
    run successfulQuote stats reply oldRendering =
      MatchRelG3CliControl.textOutput stats reply oldRendering := by
  rw [run_rendered, MatchRelG3CliControl.text_output_exact]

end RegexRel.SourceMatch.TextOut
