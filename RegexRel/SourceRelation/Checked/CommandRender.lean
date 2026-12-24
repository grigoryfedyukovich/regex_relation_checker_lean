module

public import RegexRel.SourceRelation.Checked.CommandJson

/-! Fix 04 assembles the diagnostic, witness and statistics rows into one
text draft. After the rendering clock read it appends a separate timing row. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open MatchJSON (Text lit dec quoted sum)
open MatchCLI (utf)
open MatchRelA4CliDraft (layout pinnedDraft)
open MatchRelA4CliTiming (TimingLine timingInputs)
open SourceMatch

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def showsStatistics (stats : Bool) (r : RenderReport) : Bool :=
  stats || r.fields.verdict == .unknown

def witnessLabel (c : RenderSites.TextCode) (query relation : String) : String :=
  match query with
  | "empty" => c.formats.empty
  | "overlap" => c.formats.overlap
  | "includes" => c.formats.includes
  | "equivalent" =>
    if relation == c.left then c.formats.left
    else if relation == c.right then c.formats.right
    else c.formats.fallbackPre ++ relation ++ c.formats.fallbackPost
  | _ => "matched input: "

def diagnosticRows (c : RenderSites.TextCode) (r : RenderReport) : List Text :=
  let v := r.fields.verdict
  if v == .unknown || v == .unsupported || (r.fields.query == "match" && v == .no) then
    [layout c.formats.reason [lit r.fields.diagnostic.2]] ++
      (r.input.map fun input => layout pinnedDraft.input [lit input]).toList ++
      (r.error.map fun e =>
        [layout pinnedDraft.location [dec e.location.start, dec e.location.stop]] ++
          (e.hint.map fun hint => layout pinnedDraft.hint [lit hint]).toList).getD []
  else []

def stateRow (c : RenderSites.TextCode) (r : RenderReport) : Text :=
  let f := r.fields
  layout c.formats.states
    [dec f.counts.1, (f.counts.2.1.map dec).getD (lit c.formats.dash), dec f.counts.2.2.1,
      dec f.limits.1, dec f.counts.2.2.2, dec f.limits.2.1]

def textRows (c : RenderSites.TextCode) (verbose : Bool) (r : RenderReport) : List Text :=
  [lit (RenderDerive.verdictName r.fields.verdict)] ++
    (r.fields.witness.map fun w => lit (witnessLabel c r.fields.query w.relation) ++
      quoted w.value).toList ++
    diagnosticRows c r ++ (if verbose then [stateRow c r] else [])

def textOutput (r : RenderReport) (stats : Bool) (elapsed : Nat) : Text :=
  let verbose := showsStatistics stats r
  RenderSites.printRows (textRows RenderSites.canonical04.text verbose r) ++
    (if verbose then MatchText.timing r.phases elapsed ++ ['\n'] else [])

/-- The control flow, witness quotation, format strings and patch body
are all checked against the same Fix 04 command capture. -/
theorem render_site_bound {cli : String} (image : RenderSites.Image04 cli)
    (first : Nat) (site : first ∈ [26049, 27268, 27304, 18819, 19058, 20643, 20665, 20680]) :
    ∃ body, CliFix04.body first = some body ∧ PublicPin.Bound body (Artifact.rows cli) := by
  have all := (Bool.and_eq_true_iff.mp image.bound).1
  have selected := List.all_eq_true.mp all first site
  have rows : (Artifact.rows cli).toArray.toList = Artifact.rows cli := by simp
  rw [rows] at selected
  unfold CliFix04.checkedCode at selected
  cases lookup : CliFix04.body first with
  | none => simp [lookup, Bind.bind] at selected
  | some body =>
    have checked : body.check (Artifact.rows cli) = true := by
      cases h : body.check (Artifact.rows cli)
      · simp [lookup, Bind.bind, h, guard] at selected
      · rfl
    exact ⟨body, rfl, PublicPin.Body.check_iff.mp checked⟩

/-- The publication control flow uses the same statistics guard in the
initial text draft and after the rendering clock read. -/
def runText (p : RenderSites.Program04) (stats : Bool) (r : RenderReport)
    (elapsed full : Nat) : Option ByteArray := do
  let verbose ← RenderSites.shows04 p stats (r.fields.verdict == .unknown)
  guard (p.text.stats.go verbose == if verbose then 81 else 109)
  let text := RenderSites.printRows (textRows p.text verbose r)
  match p.append.go verbose with
  | 116 =>
    let line : TimingLine := ⟨p.text.formats.timer, p.text.formats.trailing⟩
    let timing := line.render (timingInputs r.phases elapsed full)
    return RenderSites.suffix p.text.lineFeed (utf (text ++ timing ++ ['\n']))
  | 121 => return RenderSites.suffix p.text.lineFeed (utf text)
  | _ => none

theorem text_call_exact {cli : String} (image : RenderSites.Image04 cli)
    (stats : Bool) (r : RenderReport) (elapsed : Nat) :
    runText image.program stats r elapsed (sum r.phases elapsed) =
      some (utf (textOutput r stats elapsed)) := by
  rw [image.exactCode]
  have shows : RenderSites.shows04 RenderSites.canonical04 stats (r.fields.verdict == .unknown) =
      some (showsStatistics stats r) := by
    cases stats <;> rfl
  have timing : (⟨RenderSites.canonical04.text.formats.timer,
      RenderSites.canonical04.text.formats.trailing⟩ : TimingLine).render
      (timingInputs r.phases elapsed (sum r.phases elapsed)) =
      MatchText.timing r.phases elapsed := MatchRelA4CliTiming.pinned_timing_line_exact ..
  unfold runText textOutput
  rw [shows]
  cases h : showsStatistics stats r
  · change some (utf (RenderSites.printRows (textRows RenderSites.canonical04.text false r))) =
      some (utf (RenderSites.printRows (textRows RenderSites.canonical04.text false r) ++ []))
    rw [List.append_nil]
  · change some (utf (_ ++ _ ++ ['\n'])) = _
    rw [timing, List.append_assoc]
    rfl

theorem text_witness (r : RenderReport) (stats : Bool) (elapsed : Nat)
    {v : MatchReport.Evidence} (w : r.fields.witness = some v) :
    ∃ before label after : Text,
      textOutput r stats elapsed = before ++ label ++ quoted v.value ++ after := by
  let c := RenderSites.canonical04.text
  let verbose := showsStatistics stats r
  let pre := lit (RenderDerive.verdictName r.fields.verdict)
  let label := lit (witnessLabel c r.fields.query v.relation)
  let rest := diagnosticRows c r ++ (if verbose then [stateRow c r] else [])
  let timing := if verbose then MatchText.timing r.phases elapsed ++ ['\n'] else []
  refine ⟨pre ++ ['\n'], label, '\n' :: RenderSites.printRows rest ++ timing, ?_⟩
  change RenderSites.printRows (textRows c verbose r) ++ timing = _
  rw [show textRows c verbose r = pre :: (label ++ quoted v.value) :: rest by
    simp [textRows, w, pre, label, rest]]
  simp only [RenderSites.print_rows, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- This also applies to the decoded body and its post-render timing call. -/
theorem text_call_witness {cli : String} (image : RenderSites.Image04 cli)
    (r : RenderReport) (stats : Bool) (elapsed : Nat)
    {v : MatchReport.Evidence} (w : r.fields.witness = some v) :
    ∃ before label after : Text,
      runText image.program stats r elapsed (sum r.phases elapsed) =
        some (utf (before ++ label ++ quoted v.value ++ after)) := by
  obtain ⟨before, label, after, bytes⟩ := text_witness r stats elapsed w
  exact ⟨before, label, after, (text_call_exact image stats r elapsed).trans (congrArg (fun text => some (utf text)) bytes)⟩

/-- In the checked Fix 04 empty command, the historical timing marker is
an ordinary witness and the compact output contains its exact JSON quote. -/
theorem empty_timing_marker {cli : String} (image : RenderSites.Image04 cli)
    (cfg : MatchJSON.Settings) (built : RegexAbsenceCertificate.Prepared)
    (phases : MatchJSON.Phases) (elapsed : Nat) (ci : MatchCLI.CI) :
    RenderSites.textCall04 image.program ⟨false, false, ci, phases, elapsed⟩
      RenderSites.literal cfg built RenderSites.sample (sum phases elapsed) =
      some ("NO\nwitness in language: \"__REGEXREL_TIMING_LINE__\"\n".toUTF8) := by
  rw [image.exactCode, RenderSites.text_call04]
  rfl

/-- The original checked relation body now keeps the witness through either
statistics branch, including escaped content and the empty string. -/
theorem relation_text_call_witness {cli : String} (image : RenderSites.Image04 cli)
    (opts : Publication.Options) (x : RelationModel.Request) (cfg : MatchJSON.Settings)
    (built : RegexAbsenceCertificate.Prepared) (r : RustNfaBackend.BackendReport)
    {value : String} (w : r.witness = some value) :
    ∃ before label after : Text,
      RenderSites.textCall04 image.program opts x cfg built r (sum opts.phases opts.rendering) =
        some (utf (before ++ label ++ quoted value ++ after)) := by
  let verbose := opts.stats || r.verdict.isNone
  let details := if r.verdict.isNone then lit ("reason: " ++ (Rendering.diagnostic x r).2 ++ "\n") else []
  let heading := lit (Rendering.verdict r.verdict) ++ ['\n']
  let label := lit (Rendering.witnessLine x r.relation)
  let after := if verbose then Rendering.statistics cfg built r ++ MatchText.timing opts.phases opts.rendering ++
    ['\n'] else []
  refine ⟨heading, label, '\n' :: details ++ after, ?_⟩
  rw [image.exactCode, RenderSites.text_call04]
  have head : Rendering.heading x r = heading ++ label ++ quoted value ++ ('\n' :: details) := by
    simp [Rendering.heading, w, heading, label, details, List.append_assoc]
  have compact : (!opts.stats && r.verdict.isSome) = !verbose := by
    cases stats : opts.stats <;> cases result : r.verdict <;> simp [stats, result, verbose]
  rw [compact]
  cases h : verbose
  · simp [h, head, after]
  · rw [ite_eq_right (by decide : (!true : Bool) ≠ true),
      Rendering.detailed x cfg built r opts.stats opts.phases opts.rendering h, head]
    simp [after, h, List.append_assoc]

def render (json stats : Bool) (r : RenderReport) (span : Clock.Span) : ByteArray :=
  utf (if json then jsonOutput r span.millis else textOutput r stats span.millis)

theorem render_text_exact {cli : String} (image : RenderSites.Image04 cli)
    (stats : Bool) (r : RenderReport) (span : Clock.Span) :
    runText image.program stats r span.millis (sum r.phases span.millis) =
      some (render false stats r span) :=
  text_call_exact image stats r span.millis

theorem render_empty_timing_marker (r : RenderReport) (span : Clock.Span)
    (query : r.fields.query = "empty") (verdict : r.fields.verdict = .no)
    (w : r.fields.witness = some (MatchReport.makeWitness "__REGEXREL_TIMING_LINE__")) :
    render false false r span =
      "NO\nwitness in language: \"__REGEXREL_TIMING_LINE__\"\n".toUTF8 := by
  simp only [render, Bool.false_eq_true, ↓reduceIte, textOutput, showsStatistics, verdict,
    textRows, diagnosticRows, query, w, Option.map_some, Option.toList_some]
  rfl

end RegexRel.SourceRelation.Checked.Command42
