module

public import RegexRel.SourceMatch.Resource.ForwardQualified
public import RegexRel.MatchRelA4JsonCapacity
public import RegexRel.SourceMatch.JsonOutMachine

/-! Canonical pretty-JSON output reserves. The fixed UTF-8 schema is charged
with empty payloads and zero numerals, then each changing field is bounded
independently. The calculation needs the input subject and typed widths. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchJSON
open MatchRelA4OutputCapacity (bytes bytes_append decimal_width quoted_capacity utf_bytes)
open MatchRelA4TextCapacity (bytes_cons)
open MatchRelA4NumericWidths (MachineReport)
open MatchRelA4JsonCapacity (selected_json_capacity)
open MatchRelG3CliEndpoint (Input Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3RawNfa (NativeConfig)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem digits_word (n : Nat) (width : n < 2^64) : bytes (dec n) ≤ 39 :=
  (decimal_width n (width.trans (by decide))).2

private theorem decision_json_budget (subject : String) (d : Decision) (code : MatchReport.Code)
    (decisionEq : MatchReport.asDecision subject code = some d) (width : subject.length < 2^64) :
    bytes (decision.emit d) ≤ 6 * subject.utf8ByteSize + 256 := by
  have witnessDigits := digits_word subject.length width
  have quoteBytes := quoted_capacity subject
  cases code <;> simp [MatchReport.asDecision] at decisionEq
  · rw [← decisionEq]
    have reference : bytes (yesForm.emit "") ≤ 200 := by
      simp only [yesForm, wrap, yesSuffix, String.length_empty, dec, Nat.toDigits_zero]
      cbv
    simp only [decision, yesForm, wrap, field, stringField, yesSuffix, bytes_append] at reference ⊢
    omega
  · rw [← decisionEq]
    have reference : bytes (noForm.emit "") ≤ 200 := by cbv
    simp only [decision, noForm, wrap, field, stringField, bytes_append] at reference ⊢
    omega
  · rw [← decisionEq]
    have fixed : bytes (unknownForm.emit true) ≤ 256 := by cbv
    exact fixed.trans (by omega)
  · rw [← decisionEq]
    have fixed : bytes (unknownForm.emit false) ≤ 256 := by cbv
    exact fixed.trans (by omega)

private theorem assumptions_json_budget (s : Settings)
    (cap : s.cap < 2^64) (timeout : s.timeout < 2^64) (repetitions : s.repeatBound < 2^64) :
    bytes (assumptions.emit s) ≤ 640 := by
  have reference (a d : Bool) : bytes (assumptions.emit ⟨a,0,0,0,d⟩) ≤ 512 := by
    cases a <;> cases d
    all_goals
      simp only [assumptions, via, pair, stateCap, deadline, repeats, quantity, wrap, numeric, dec,
        Nat.toDigits_zero]
      cbv
  have capDigits := digits_word _ cap
  have timeoutDigits := digits_word _ timeout
  have repDigits := digits_word _ repetitions
  have fixed := reference s.ascii s.dotNewline
  simp only [assumptions, via, pair, stateCap, deadline, repeats, quantity, wrap, numeric,
    bytes_append] at fixed ⊢
  omega

private theorem counts_json_budget (c : Counters)
    (left : c.left < 2^64) (visited : c.visited < 2^64) (generated : c.generated < 2^64) :
    bytes (counts.emit c) ≤ 512 := by
  have fixed : bytes (counts.emit ⟨0,0,0⟩) ≤ 256 := by
    simp only [counts, via, pair, leftCount, visits, moves, wrap, commaNat, numeric, dec,
      Nat.toDigits_zero]
    cbv
  have leftDigits := digits_word _ left
  have visitedDigits := digits_word _ visited
  have generatedDigits := digits_word _ generated
  simp only [counts, via, pair, leftCount, visits, moves, wrap, commaNat, numeric, bytes_append] at fixed ⊢
  omega

private theorem copied_json_budget (s : Settings) (cap : s.cap < 2^64) (timeout : s.timeout < 2^64) :
    bytes (copied.emit (limits s)) ≤ 384 := by
  have reference (a : Bool) : bytes (copied.emit (0,0,a)) ≤ 256 := by
    cases a
    all_goals
      simp only [copied, pair, maxStates, timeoutMs, wrap, commaNat, numeric, dec, Nat.toDigits_zero]
      cbv
  have fixed := reference s.ascii
  have capDigits := digits_word _ cap
  have timeoutDigits := digits_word _ timeout
  simp only [copied, limits, pair, maxStates, timeoutMs, wrap, commaNat, numeric, bytes_append] at fixed ⊢
  omega

private theorem time_json_budget (p : Phases) (render : Nat) (fits : sum p render < 2^128) :
    bytes (times.emit p) ≤ 640 := by
  have fixed : bytes (times.emit ⟨0,0,0,0,0⟩) ≤ 384 := by
    simp only [times, via, pair, parsing, building, backTime, extraction, validation, wrap, commaNat,
      numeric, dec, Nat.toDigits_zero]
    cbv
  unfold sum at fits
  have b1 := (decimal_width p.parse (by omega)).2
  have b2 := (decimal_width p.build (by omega)).2
  have b3 := (decimal_width p.backend (by omega)).2
  have b4 := (decimal_width p.extract (by omega)).2
  have b5 := (decimal_width p.validate (by omega)).2
  simp only [times, via, pair, parsing, building, backTime, extraction, validation, wrap, commaNat,
    numeric, bytes_append] at fixed ⊢
  omega

/-- Maximum length of the draft, patched intermediate, and final JSON body,
excluding the independent startup header. -/
def forwardJsonBytes (subject : String) : Nat := 6 * subject.utf8ByteSize + 4096

private theorem json_draft_budget (subject : String) (doc : Document) (code : MatchReport.Code)
    (decisionEq : MatchReport.asDecision subject code = some doc.pre.d)
    (width : subject.length < 2^64) (typed : MachineReport (.normal doc))
    (repeatWidth : doc.pre.settings.repeatBound < 2^64) (time : sum doc.pre.phases doc.renderingMs < 2^128) :
    bytes (MatchRelF3.jsonDraft .automata .forward (.normal doc) 0) + 77 ≤ forwardJsonBytes subject := by
  have d := decision_json_budget subject doc.pre.d code decisionEq width
  have a := assumptions_json_budget doc.pre.settings typed.cap typed.timeout repeatWidth
  have c := counts_json_budget doc.pre.counters typed.left typed.visited typed.generated
  have v := copied_json_budget doc.pre.settings typed.cap typed.timeout
  have t := time_json_budget doc.pre.phases doc.renderingMs time
  have elapsed : sum doc.pre.phases 0 < 2^128 := by unfold sum at time ⊢; omega
  have totalDigits := (decimal_width (sum doc.pre.phases 0) elapsed).2
  have zero : bytes (dec 0) ≤ 39 := (decimal_width 0 (by decide)).2
  have hdr : bytes (MatchRelF3.selectedHeader .automata .forward).text ≤ 256 := by cbv
  have sem (dots : Bool) : bytes (MatchRelF3.selectedSemantics .automata .forward dots) ≤ 384 := by
    cases dots <;> cbv
  have endPart := sem doc.pre.settings.dotNewline
  have marks : bytes (marker rendering) + bytes gap + bytes (marker total) + bytes indent +
      '\n'.utf8Size ≤ 128 := by cbv
  simp only [MatchRelF3.jsonDraft, MatchText.metrics, assembled, cat, MatchRelF3.replyBody,
    MatchRelF3.normalBody, contents, via, sections, parts, pair, MatchRelF3.dotSetting,
    bytes_append, bytes_cons, forwardJsonBytes]
  omega

/-- During the modeled sink append the old prefix, the incoming chunk and
the newly collected prefix may coexist. This is a payload length, with
capacity growth handled separately by the vector allocation contract. -/
def jsonAppendPayload (previous : List Text) (chunk : Text) : Nat :=
  (MatchCLI.utf previous.flatten).size + (MatchCLI.utf chunk).size +
    (MatchCLI.utf (previous.flatten ++ chunk)).size

theorem json_append_payload {cap : Nat} {parts previous suffix : List Text} {chunk : Text}
    (fits : ∀ first last, parts = first ++ last → bytes first.flatten ≤ cap)
    (atChunk : parts = previous ++ chunk :: suffix) : jsonAppendPayload previous chunk ≤ 2 * cap := by
  have room := fits (previous ++ [chunk]) suffix (by simpa only [List.append_assoc, List.singleton_append]
    using atChunk)
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, bytes_append]
    at room
  simp only [jsonAppendPayload, utf_bytes, bytes_append]
  omega

/-- The allocation ceiling is independent of the chosen verdict and observed
timing fields. The exact canonical byte stream is already identified by the
publication receipt. The same reserve covers the initial JSON draft, all its
formatter chunk prefixes, the first timing patch, and the complete body. -/
theorem forward_json_publication {I S : Type} {files : ProcessPin.Files}
    {states edges ns : Nat} {t : Public.Time} {svc : Argv.Services} {args : List String}
    {input : Input} {fs : Services I S} {fmt : Format I S} {cfg : NativeConfig}
    {header : ByteArray} {r : Receipt}
    (h : Publish.Published files states edges t ns svc args input fs fmt cfg header r)
    (selection : input.options.selection = defaultSelection)
    (mode : input.options.json = true) (width : input.subject.utf8ByteSize ≤ 2^30) :
    let a := Publish.answer input fs states edges t ns r
    let cap := forwardJsonBytes input.subject
    bytes (MatchRelF3.jsonDraft .automata .forward a 0) ≤ cap ∧
    bytes (MatchRelA4JsonCapacity.intermediate .automata .forward a 0 (MatchText.metrics a).2.2) ≤ cap ∧
    (Publish.bytes input a).size ≤ cap ∧ (header ++ Publish.bytes input a).size ≤ header.size + cap ∧
    (∀ msg, JsonOut.run (JsonOut.limited cap msg) (JsonOut.invocation .automata .forward a 0) =
      some (.ok (Publish.bytes input a))) ∧
    ∃ parts,
      JsonOut.chunks (JsonOut.invocation .automata .forward a 0) = some parts ∧
      (∀ first last, parts = first ++ last → bytes first.flatten ≤ cap) ∧
      ∀ previous chunk rest, parts = previous ++ chunk :: rest →
        jsonAppendPayload previous chunk ≤ 2 * cap := by
  dsimp only
  let j := input.job fs states edges
  let doc := r.analysis.document j r.config (Publish.session t input.options.selection ns)
  let a : MatchCLI.Reply := .normal doc
  have typed : MachineReport a := by
    obtain ⟨left, visited, generated, cap, timeout, detail⟩ :=
      MatchRelG3PublicationWidths.normal_machine_widths
        (MatchRelG3CliEndpoint.platform states edges) (input.job_typed fs states edges)
        (MatchRelG3CliEndpoint.target states edges) (width.trans_lt (by decide)) h.detail.model
    exact ⟨left, visited, generated, cap, timeout, detail⟩
  have symbols := scalar_slots_le_bytes input.subject
  have chars : input.subject.length < 2^64 := by
    rw [scalarSlots, String.length_toList] at symbols
    omega
  have repeatWidth : doc.pre.settings.repeatBound < 2^64 := by
    change (MatchConfig.request j r.config).policy.maxRepeat < 2^64
    rw [h.detail.args]
    exact cfg.repeat_fits.trans_lt (by decide : MatchRelG3CliEndpoint.wordMax < 2^64)
  have draft := json_draft_budget input.subject doc r.analysis.raw.code h.detail.model.2.1.decision
    chars typed repeatWidth h.fits
  have draftFits := (Nat.le_add_right ..).trans draft
  have addressable : forwardJsonBytes input.subject < 2^64 := by
    unfold forwardJsonBytes
    omega
  have patched := selected_json_capacity .automata .forward a 0 h.fits _ draft addressable
  have body : (Publish.bytes input a).size ≤ forwardJsonBytes input.subject := by
    simpa only [Publish.bytes, mode, selection, defaultSelection, MatchOrient.mode, ite_true] using patched.2.1
  obtain ⟨parts, chunked, flattened⟩ := JsonOut.chunks_exact .automata .forward a 0
  have combined : (header ++ Publish.bytes input a).size ≤ header.size + forwardJsonBytes input.subject := by
    rw [ByteArray.size_append]
    exact Nat.add_le_add_left body _
  have running (msg : String) :
      JsonOut.run (JsonOut.limited (forwardJsonBytes input.subject) msg)
        (JsonOut.invocation .automata .forward a 0) = some (.ok (Publish.bytes input a)) := by
    rw [JsonOut.limited_run, ite_eq_left (by rw [utf_bytes]; exact draftFits)]
    rw [JsonOut.render_exact]
    have time : MatchCLI.elapsed (.result a) < 2^128 := h.fits
    rw [ite_eq_left time]
    simp only [Publish.bytes, mode, selection, defaultSelection, MatchOrient.mode, ite_true]
  have prefixes := MatchRelA4JsonCapacity.fits_all_chunk_prefixes parts
    (forwardJsonBytes input.subject) (by rwa [flattened])
  exact ⟨draftFits,patched.1,body,combined,running,parts,chunked,prefixes,
    fun _ _ _ => json_append_payload prefixes⟩

/-- The ordinary pretty-JSON route uses the same graph, worker, lifetime and
output allowances on a single receipt, with subject width from preflight. -/
theorem forward_match_reserve_pretty_json {I S : Type} {files : ProcessPin.Files}
    {p : MatchRelA1MirDecode.Lookup} {t : Public.Time} {ns : Nat}
    {svc : Argv.Services} {args : List String} {input : Input} {fs : Services I S} {fmt : Format I S}
    {cfg : NativeConfig} {header : ByteArray} {tree : RustParserRecursive.Parsed}
    (pin : ProcessPin.load files = some p) (ordinary : Argv.Ordinary svc args input)
    (startup : Config.startup input fs fmt = .ok (cfg,header))
    (selection : input.options.selection = defaultSelection) (mode : input.options.json = true)
    (prepared : prepare cfg input.pattern input.subject = .ok tree)
    (time : t.Valid input.subject.length) (rendered : MatchRelG3MeterWidths.DurationReading ns) :
    ∃ r report out,
      Publish.Published files (planFor tree).states (planFor tree).edges t ns
        svc args input fs fmt cfg header r ∧
      ForwardPhases input cfg tree r.analysis.graph ∧
      NfaReserve.Bound (forwardWorker input t cfg tree r) Public.collisions report out ∧
      out.live.report.raw = r.analysis.raw ∧
      let a := Publish.answer input fs (planFor tree).states (planFor tree).edges t ns r
      let cap := forwardJsonBytes input.subject
      Build.CanGrow 1 cap ∧
      (header ++ Publish.bytes input a).size ≤ header.size + cap ∧
      ∀ msg, JsonOut.run (JsonOut.limited cap msg) (JsonOut.invocation .automata .forward a 0) =
        some (.ok (Publish.bytes input a)) := by
  obtain ⟨r,report,out,pub,phases,_,worker,raw,_,_,_⟩ :=
    forward_match_reserve_with_phases pin ordinary startup selection prepared time rendered
  have width := (prepare_ok.mp prepared).2.2.2.2
  obtain ⟨_,_,_,wire,writer,_⟩ := forward_json_publication pub selection mode width
  refine ⟨r,report,out,pub,phases,worker,raw,Build.grow_arithmetic (by decide) ?_,wire,writer⟩
  unfold MatchRelC1NfaResource.FitsLayout MatchRelC1NfaResource.requestCeiling forwardJsonBytes
  omega

end RegexRel.SourceMatch.Resource
