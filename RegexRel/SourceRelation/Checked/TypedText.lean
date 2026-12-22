module

public import RegexRel.SourceRelation.Checked.TimedJsonDraft

/-! Text publication consumes the actual report borrow. Its fields feed
the text helper and the refreshed timing borrow separately. The two
callers expose their search result and selected range. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TypedText

open SourceMatch
open SourceMatch.Artifact (rows)
open MatchJSON (Text Phases Settings lit quoted sum)
open MatchCLI (utf Status)
open RegexAbsenceCertificate (Prepared)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open MatchRelA4CliDraft (layout)
open MatchRelA4CliTiming (TimingLine pinnedTimingLine timingInputs)
open MatchRelA4ReportLeaves (timingFields witnessNew)
open RenderSites (TextCode row number stringArg)
open Publication (Options)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

structure Layout where
  verdicts : List String
  figures : List Nat
  quoteFailure : String
  deriving DecidableEq, Repr

def layoutExpected : Layout := ⟨["YES","NO","UNKNOWN","UNSUPPORTED"],[0,1,2,4,3,5],"<invalid>"⟩

def readLayout (library cli : Array String) (shift : Nat) : Option Layout := do
  let verdicts ← [64201,64196,64191,64186].mapM fun i => do stringArg (← row library i)
  let figures ← [20340,20341,20351,20352,20353,20354].mapM fun i => do
    number (← row cli (i+shift)) "Statistics)."
  let fallback ← stringArg (← row cli (20648+shift))
  return ⟨verdicts,figures,fallback⟩

def helperSites : List (Nat × String) := [
  (19904,"_7 = copy ((*_1).4: regexrel::Verdict);"),
  (19905,"_6 = Verdict::as_str(move _7) -> [return: bb2, unwind unreachable];"),
  (19923,"_8 = &((*_1).5: std::option::Option<regexrel::Witness>);"),
  (19929,"_10 = &(((*_8) as Some).0: regexrel::Witness);"),
  (19930,"_13 = &((*_10).0: std::string::String);"),
  (19931,"_12 = serde_json::to_string::<std::string::String>(copy _13) -> [return: bb6, unwind unreachable];"),
  (19939,"_15 = discriminant(((*_1).3: regexrel::Query));"),
  (19962,"_33 = &((*_10).1: std::string::String);"),
  (20140,"_84 = discriminant(((*_1).4: regexrel::Verdict));"),
  (20191,"_97 = &(((*_1).6: regexrel::report::Diagnostic).1: std::string::String);"),
  (20355,"_154 = (move _155, move _156, move _160, move _161, move _162, move _163);"),
  (20386,"_164 = [move _165, move _166, move _167, move _168, move _169, move _170];"),
  (20491,"_204 = const TIMING_PLACEHOLDER;"),
  (20501,"_207 = std::string::String::new() -> [return: bb113, unwind unreachable];"),
  (20505,"_205 = Vec::<std::string::String>::push(move _206, move _207) -> [return: bb114, unwind unreachable];"),
  (20514,"_210 = const \"\\n\";"),
  (20515,"_0 = std::slice::<impl [std::string::String]>::join::<&str>(copy _208, move _210) -> [return: bb116, unwind unreachable];"),
  (20672,"_0 = <usize as ToString>::to_string(move _3) -> [return: bb1, unwind unreachable];"),
  (19103,"_4 = (move _5, move _6, move _7, move _8, move _9, move _10, move _11);"),
  (19139,"_12 = [move _13, move _14, move _15, move _16, move _17, move _18, move _19];")]

def runSites : List (Nat × String) := [
  (17603,"_176 = &_99;"),
  (17605,"_175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"),
  (17619,"(((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128) = move _178;"),
  (17621,"_182 = Timings::refresh_total(move _183) -> [return: bb114, unwind unreachable];")]

def patchSites : List (Nat × String × String) := [
  (17640,"_190 = &((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);",
    "_194 = &((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"),
  (17641,"_189 = render_timing_line(copy _190) -> [return: bb118, unwind unreachable];",
    "_193 = render_timing_line(copy _194) -> [return: bb119, unwind unreachable];"),
  (17651,"_197 = AddWithOverflow(copy _188, copy _195);",
    "_201 = AddWithOverflow(copy _192, copy _199);"),
  (17657,"_193 = std::ops::Range::<usize> { start: copy _188, end: move _194 };",
    "_197 = std::ops::Range::<usize> { start: copy _192, end: move _198 };"),
  (17663,"_191 = std::string::String::replace_range::<std::ops::Range<usize>>(move _192, move _193, copy _198) -> [return: bb122, unwind unreachable];",
    "_195 = std::string::String::replace_range::<std::ops::Range<usize>>(move _196, move _197, copy _202) -> [return: bb123, unwind unreachable];")]

def imageSites (library original guarded : Array String) : Bool :=
  row library 64178 == some "switchInt(move _2) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];" &&
  helperSites.all (fun (line, code) =>
    row original line == some code && row guarded (line+53) == some code) &&
  runSites.all (fun (line, code) =>
    row original line == some code &&
    row guarded (line+4) == some (GuardSites.shifted code)) &&
  patchSites.all (fun (line, before, after) =>
    row original line == some before && row guarded (line+11) == some after)

structure Image (mir original guarded : String) where
  before : AnalysisRender.Image mir original
  after : GuardSites.Program
  patched : GuardSites.decode original guarded = some after
  originalLayout : Layout
  guardedLayout : Layout
  beforeRead : readLayout (rows mir).toArray (rows original).toArray 0 = some originalLayout
  afterRead : readLayout (rows mir).toArray (rows guarded).toArray 53 = some guardedLayout
  layouts : originalLayout = layoutExpected ∧ guardedLayout = layoutExpected
  sites : imageSites (rows mir).toArray (rows original).toArray (rows guarded).toArray = true
  timing : Trust.TimingCertificate (rows mir)

def decode (mir original guarded : String) : Option (Image mir original guarded) := do
  let before ← AnalysisRender.decode mir original
  let timing ← Trust.certifyTimings (rows mir)
  match patched : GuardSites.decode original guarded,
      b : readLayout (rows mir).toArray (rows original).toArray 0,
      a : readLayout (rows mir).toArray (rows guarded).toArray 53 with
  | some after,some originalLayout,some guardedLayout =>
    if h : originalLayout = layoutExpected ∧ guardedLayout = layoutExpected then
      if sites : imageSites (rows mir).toArray (rows original).toArray (rows guarded).toArray = true then
        some ⟨before,after,patched,originalLayout,guardedLayout,b,a,h,sites,timing⟩
      else none
    else none
  | _,_,_ => none

def target (c : TextCode) : String → Option Nat
  | "empty" => some c.empty
  | "overlap" => some c.overlap
  | "includes" => some c.includes
  | "equivalent" => some c.equivalent
  | _ => none

def label (c : TextCode) (query relation : String) : Option String := do
  match ← target c query with
  | 10 => some c.formats.empty
  | 13 => some c.formats.overlap
  | 12 => some c.formats.includes
  | 11 =>
    let next := c.checkLeft.go (relation == c.left)
    let dest := if next = 23 then c.checkRight.go (relation == c.right) else next
    match dest with
    | 22 => some c.formats.left
    | 24 => some c.formats.right
    | 21 => some (c.formats.fallbackPre ++ relation ++ c.formats.fallbackPost)
    | _ => none
  | _ => none

abbrev Quote := String → Except String Text

def quote : Quote := fun word => .ok (quoted word)

def witnessRows (c : TextCode) (reads : Layout) (q : Quote) (fields : AuxRoute.ReportFields) :
    Option (List Text) := do
  match fields.witness, c.absent, c.someWitness with
  | none, 45, _ => return []
  | some w, _, 5 =>
    let heading ← label c fields.query w.relation
    let escaped := match q w.value with
      | .ok text => text
      | .error _ => lit reads.quoteFailure
    return [lit heading ++ escaped]
  | _,_,_ => none

def figureAt (fmt : RenderSites.Formats) (f : AuxRoute.ReportFields) : Nat → Option Text
  | 0 => some (lit (toString f.counts.1))
  | 1 => some (lit ((f.counts.2.1.map toString).getD fmt.dash))
  | 2 => some (lit (toString f.counts.2.2.1))
  | 3 => some (lit (toString f.counts.2.2.2))
  | 4 => some (lit (toString f.limits.1))
  | 5 => some (lit (toString f.limits.2.1))
  | _ => none

def bit : Status → Option (Option Bool)
  | .yes => some (some true)
  | .no => some (some false)
  | .unknown => some none
  | .unsupported => none

def draft (c : TextCode) (reads : Layout) (q : Quote)
    (stats : Bool) (f : AuxRoute.ReportFields) : Option Text := do
  let verdict ← bit f.verdict
  let first ← reads.verdicts[MatchRelA4CliDraft.verdictIndex f.verdict]?
  let witness ← witnessRows c reads q f
  let reasons := if verdict.isNone && c.diagnostic == 47 then
      [layout c.formats.reason [lit f.diagnostic.2]] else []
  let lines := [lit first] ++ witness ++ reasons
  let showStats ← RenderSites.footer c stats verdict.isNone
  if showStats then
    let args ← reads.figures.mapM (figureAt c.formats f)
    return RenderSites.printRows (lines ++ [layout c.formats.states args,lit c.placeholder])
  else return RenderSites.printRows lines

theorem label_exact (x : Request) (r : BackendReport) :
    label RenderSites.canonical.text (Rendering.name x) (AuxRoute.relationText r) =
      some (Rendering.witnessLine x r.relation) := by
  cases x with
  | empty => rfl
  | pair k =>
    cases k with
    | overlap | inclusion => rfl
    | equivalence =>
      cases h : r.relation with
      | none => simp only [AuxRoute.relationText,h]; rfl
      | some t => cases t <;> simp only [AuxRoute.relationText,h] <;> rfl

theorem bit_exact (v : Option Bool) : bit (Publication.status v) = some v := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

theorem verdict_exact (v : Option Bool) :
    layoutExpected.verdicts[MatchRelA4CliDraft.verdictIndex (Publication.status v)]? =
      some (Rendering.verdict v) := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

theorem witness_exact (x : Request) (s : Settings) (b : Prepared) (r : BackendReport) (p : Phases) :
    witnessRows RenderSites.canonical.text layoutExpected quote (ReportReturn.measuredFields x s b r p) =
      some ((r.witness.map fun w => lit (Rendering.witnessLine x r.relation) ++ quoted w).toList) := by
  have fields : (ReportReturn.measuredFields x s b r p).witness =
      r.witness.map (fun w => witnessNew w (AuxRoute.relationText r)) := rfl
  unfold witnessRows
  rw [fields]
  cases r.witness with
  | none => rfl
  | some w =>
    change (label RenderSites.canonical.text (Rendering.name x) (AuxRoute.relationText r)).bind _ = _
    rw [label_exact,Option.bind_some]
    rfl

theorem draft_exact (x : Request) (s : Settings) (b : Prepared) (r : BackendReport) (p : Phases)
    (stats : Bool) (v : OutcomeReport.verdict x r = Publication.status r.verdict) :
    draft RenderSites.canonical.text layoutExpected quote stats (ReportReturn.measuredFields x s b r p) =
      some (RenderSites.before x s b r stats) := by
  have verdict : (ReportReturn.measuredFields x s b r p).verdict = Publication.status r.verdict := v
  have diagnosis : (ReportReturn.measuredFields x s b r p).diagnostic = Rendering.diagnostic x r := rfl
  have figures :
      layoutExpected.figures.mapM (figureAt RenderSites.canonical.text.formats
        (ReportReturn.measuredFields x s b r p)) =
        some [lit (toString (Rendering.sizes b).1),
          lit (((Rendering.sizes b).2.map toString).getD RenderSites.canonical.text.formats.dash),
          lit (toString r.nodes),lit (toString s.cap),lit (toString r.transitions),lit (toString s.timeout)] := rfl
  have ref := RenderSites.draft_exact x s b r stats
  unfold draft
  rw [verdict,bit_exact]
  simp only [Bind.bind,Option.bind_some,verdict_exact,witness_exact,RenderSites.footer_exact,figures,diagnosis]
  rw [← ref]
  simp only [RenderSites.draft,RenderSites.witness_rows,RenderSites.footer_exact,Bind.bind,Option.bind_some]
  split <;> rfl

structure Edit where
  draftBytes : ByteArray
  rawIndex : Option Nat
  selectedIndex : Option Nat
  timingBytes : Option ByteArray
  body : ByteArray
  deriving DecidableEq

def originalPatch (bytes marker timing : ByteArray) (found : Option Nat) : Option ByteArray :=
  match found with
  | none => some bytes
  | some i => MatchBytes.replaceRange bytes timing i (i+marker.size)

/-- Only the Some arm calls the timing helper. A filtered-out hit
leaves the draft bytes intact. -/
def finalize (candidate : Option GuardSites.Filter) (c : TextCode) (o : Options)
    (v : Option Bool) (draftText : Text) (ts : List Nat) : Option Edit := do
  let bytes := utf draftText
  let marker := utf (lit c.placeholder)
  let found := if c.backwards then MatchBytes.rfind bytes marker else JsonOut.find bytes marker
  let kept ← match candidate with
    | none => some found
    | some guardCode => GuardSites.filter guardCode o v found
  let rendered := kept.map fun _ =>
    utf (TimingLine.render ⟨c.formats.timer,c.formats.trailing⟩ ts)
  let timing := rendered.getD ByteArray.empty
  let patched ← match candidate with
    | none => originalPatch bytes marker timing kept
    | some guardCode => GuardSites.dispatch guardCode bytes marker timing kept
  return ⟨bytes,found,kept,rendered,RenderSites.suffix c.lineFeed patched⟩

structure Trace where
  refreshed : AuxRoute.ReportFields
  marker : Edit
  seen : Delivery.Seen
  deriving DecidableEq

def execute {mir original guarded : String} (image : Image mir original guarded)
    (repair : Bool) (q : Quote) (header : ByteArray) (o : Options)
    (f : AuxRoute.ReportFields) : Option Trace := do
  guard (!o.json)
  let c := if repair then image.after.source.text else image.before.text.text
  let reads := if repair then image.guardedLayout else image.originalLayout
  let v ← bit f.verdict
  let stats ← RenderSites.flag o c.flag
  let text ← draft c reads q stats f
  let updated ← TimedJsonDraft.certifiedRefresh image.timing f o.rendering
  let marker ← finalize (if repair then some image.after.predicate else none)
    c o v text updated.baseTimings
  let failure := UInt8.ofNat o.ci.value
  let exit ← if repair then GuardSites.exit image.after.tail o.ci.rule f.verdict failure
    else Delivery.exit image.before.delivery.code o.ci.rule f.verdict failure
  return ⟨updated,marker,⟨.exit exit,header ++ marker.body,ByteArray.empty⟩⟩


theorem finalize_exact (repair : Bool) (o : Options) (v : Option Bool) (d : Text) :
    let found := MatchBytes.rfind (utf d) (utf MatchText.slot)
    let enabled := !repair || o.stats || v.isNone
    let selected := if enabled then found else none
    let timer := utf (MatchText.timing o.phases o.rendering)
    let result := utf (if enabled then MatchText.finishText o.phases o.rendering d else d)
    finalize (if repair then some GuardSites.expected else none) RenderSites.canonical.text o v d
        (timingFields o.phases o.rendering (sum o.phases o.rendering)) =
      some ⟨utf d,found,selected,selected.map (fun _ => timer),result⟩ := by
  dsimp only
  let bytes := utf d
  let marker := utf MatchText.slot
  let found := MatchBytes.rfind bytes marker
  let clock := utf (MatchText.timing o.phases o.rendering)
  have line : TimingLine.render
       ⟨RenderSites.canonical.text.formats.timer,RenderSites.canonical.text.formats.trailing⟩
       (timingFields o.phases o.rendering (sum o.phases o.rendering)) = MatchText.timing o.phases o.rendering :=
    MatchRelA4CliTiming.pinned_timing_line_exact _ _
  have replaced :
      originalPatch bytes marker clock found = some (utf (MatchText.finishText o.phases o.rendering d)) := by
    have patch := RenderSites.text_finish d o.phases o.rendering
    change MatchBytes.patchBytes bytes marker
      (utf (pinnedTimingLine.render (timingInputs o.phases o.rendering (sum o.phases o.rendering)))) = _ at patch
    rw [MatchRelA4CliTiming.pinned_timing_line_exact] at patch
    exact patch
  have dispatch (kept : Option Nat) (t : ByteArray) :
      GuardSites.dispatch GuardSites.expected bytes marker t kept =
        originalPatch bytes marker t kept := by cases kept <;> rfl
  have drops (kept : Option Nat) :
      originalPatch bytes marker ((kept.map fun _ => clock).getD ByteArray.empty) kept =
        originalPatch bytes marker clock kept := by cases kept <;> rfl
  cases repair
  · change ((originalPatch bytes marker ((found.map fun _ => utf
        (TimingLine.render ⟨RenderSites.canonical.text.formats.timer,RenderSites.canonical.text.formats.trailing⟩
          (timingFields o.phases o.rendering (sum o.phases o.rendering)))).getD ByteArray.empty) found).bind _) = _
    rw [line,drops,replaced]
    rfl
  · change (GuardSites.filter GuardSites.expected o v found).bind _ = _
    rw [GuardSites.filter_exact]
    let use := o.stats || v.isNone
    let kept := if use then found else none
    change (GuardSites.dispatch GuardSites.expected bytes marker
      ((kept.map fun _ => utf (TimingLine.render
        ⟨RenderSites.canonical.text.formats.timer,RenderSites.canonical.text.formats.trailing⟩
        (timingFields o.phases o.rendering (sum o.phases o.rendering)))).getD ByteArray.empty) kept).bind _ = _
    rw [line,dispatch,drops]
    change (originalPatch bytes marker clock kept).bind
      (fun patched => some (Edit.mk bytes found kept (kept.map (fun _ => clock)) patched)) =
        some (Edit.mk bytes found kept (kept.map (fun _ => clock))
          (utf (if use then MatchText.finishText o.phases o.rendering d else d)))
    by_cases h : use = true
    · rw [show kept = found from ite_eq_left h,replaced,ite_eq_left h,Option.bind_some]
    · rw [show kept = none from ite_eq_right h,ite_eq_right h]
      rfl

def processed (repair : Bool) (o : Options) (x : Request)
    (s : Settings) (b : Prepared) (r : BackendReport) : Text :=
  if !repair || o.stats || r.verdict.isNone then
    Rendering.text x s b r o.stats o.phases o.rendering
  else Rendering.heading x r

theorem execute_exact {mir original guarded : String} (image : Image mir original guarded)
    (repair : Bool) (header : ByteArray) (o : Options) (x : Request) (s : Settings)
    (b : Prepared) (r : BackendReport) (plain : o.json = false)
    (v : OutcomeReport.verdict x r = Publication.status r.verdict)
    (fits : MatchJSON.Fits128 o.phases o.rendering) :
    let f := ReportReturn.measuredFields x s b r o.phases
    let times := timingFields o.phases o.rendering (sum o.phases o.rendering)
    let text := RenderSites.before x s b r o.stats
    let found := MatchBytes.rfind (utf text) (utf MatchText.slot)
    let selected := if !repair || o.stats || r.verdict.isNone then found else none
    let timer := selected.map fun _ => utf (MatchText.timing o.phases o.rendering)
    let body := utf (processed repair o x s b r)
    execute image repair quote header o f =
      some ⟨{f with baseTimings := times},⟨utf text,found,selected,timer,body⟩,
        ⟨.exit (Publication.code o r),header ++ body,ByteArray.empty⟩⟩ := by
  dsimp only
  let f := ReportReturn.measuredFields x s b r o.phases
  have verdict : f.verdict = Publication.status r.verdict := v
  have timings : f.baseTimings = timingFields o.phases 0 (sum o.phases 0) := rfl
  have upd := (TimedJsonDraft.certified_refresh_same image.timing f o.phases o.rendering _ timings).trans
    (TimedJsonDraft.refresh_report f o.phases o.rendering _ timings fits)
  have old := (RenderSites.decode_iff.mp image.before.textBound).2.1
  have new := GuardSites.canonical_program image.patched
  have stat : RenderSites.flag o RenderSites.canonical.text.flag = some o.stats := rfl
  have render := finalize_exact repair o r.verdict (RenderSites.before x s b r o.stats)
  have body : (if !repair || o.stats || r.verdict.isNone then
        MatchText.finishText o.phases o.rendering (RenderSites.before x s b r o.stats)
      else RenderSites.before x s b r o.stats) = processed repair o x s b r := by
    unfold processed Rendering.text RenderSites.before
    cases repair <;> cases o.stats <;> cases r.verdict <;> rfl
  dsimp only at render
  rw [body] at render
  change execute image repair quote header o f = _
  unfold execute
  rw [old,new,image.layouts.1,image.layouts.2,plain]
  have renderCode :
      (if repair then GuardSites.canonical.source.text else RenderSites.canonical.text) =
        RenderSites.canonical.text := by cases repair <;> rfl
  rw [renderCode,ite_self]
  have dr : draft RenderSites.canonical.text layoutExpected quote o.stats f =
      some (RenderSites.before x s b r o.stats) := draft_exact x s b r o.phases o.stats v
  simp only [Bool.not_false,guard,↓reduceIte,pure,Bind.bind,Option.bind_some,verdict,bit_exact,stat,
    dr,upd,GuardSites.canonical,render,Delivery.exit_exact,GuardSites.exit_exact]
  let times := timingFields o.phases o.rendering (sum o.phases o.rendering)
  have keep : ({f with verdict := Publication.status r.verdict, baseTimings := times}) =
      {f with baseTimings := times} := by
    rw [← verdict]
  rw [ite_self,keep]
  rfl

open RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {I S σ : Type} [BEq σ] [LawfulBEq σ]
  {targetName : String} {early : Bool} {limit : Limit} {limits : Schema.Limits}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {fmt : Format I S} {raw : List ClockSites.Reading} {file : ByteArray}
  {claim : Delivery.Seen} {ans : PairedReceipt.Pair}

/-- The validated return supplies every report field read by both text
executions. The guarded text printer consumes the candidate image, the
original printer consumes the pinned image, and the same reached report
is available unmodified to the direct caller. -/
theorem accepted (program : VerifiedRoute.Program pg)
    (image : Image pin.mir pg.guarded.image.cli pg.guarded.candidate.cli)
    (digest : KeyRoute.Feed → σ)
    (ok : VerifiedRoute.check program targetName early limit limits svc argv fs fmt raw file claim = some ans) :
    ∃ (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      VerifiedRoute.Agreement program digest targetName early limit limits svc argv fs fmt raw file
        claim ans l p r ∧ ReportLanguages.Returned program limits ans l p r ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
      let x := l.route.val.fields.request
      let cfg := l.route.val.cfg.settings
      let header := PairedOutput.prefixBytes early l
      let opts := (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options
      let fields := ReportReturn.measuredFields x cfg p.graphs pk.result.reply pk.clock.phases
      (∀ word, r.timed.worker.reason = .found word →
        WitnessBytes.extract program.base.path r.timed.worker.after.store
            (WitnessReplay.allowance l.route.val.cfg.cap.toNat) =
          some (fields.witness.map fun evidence => evidence.value.toUTF8) ∧
        fields.witness.map (fun evidence => (evidence.value,evidence.codepoints)) =
          some (RustSearchWitness.encode word,word.length)) ∧
      (∀ service, AnalysisRender.measured image.before false header argv x cfg p.graphs r.timed
        opts.json opts.stats opts.ci service =
          some ⟨⟨ReceiverRoute.expectedTrace false x,AnalysisRender.selectionView false,
            .report pk.result.reply fields⟩,.direct (.ok (pk.result.reply,fields))⟩) ∧
      (opts.json = false →
        (∀ service, AnalysisRender.measured image.before true header argv x cfg p.graphs r.timed
          opts.json opts.stats opts.ci service =
            some ⟨⟨ReceiverRoute.expectedTrace true x,AnalysisRender.selectionView true,
              .report pk.result.reply fields⟩,.cli claim [175,99,94,1]⟩) ∧
        ∃ old new,
          execute image false quote header opts fields = some old ∧
          execute image true quote header opts fields = some new ∧
          old.seen = claim ∧ new.seen = ans.guardedSeen ∧
          old.refreshed.baseTimings = timingFields opts.phases opts.rendering (sum opts.phases opts.rendering) ∧
          old.refreshed = new.refreshed ∧ old.marker.rawIndex = new.marker.rawIndex ∧
          old.marker.selectedIndex = old.marker.rawIndex ∧
          new.marker.selectedIndex =
            (if opts.stats || pk.result.reply.verdict.isNone then new.marker.rawIndex else none)) := by
  obtain ⟨l,p,r,agreement,returned,witness,runs⟩ := AnalysisRender.accepted program image.before digest ok
  refine ⟨l,p,r,agreement,returned,witness,fun service => (runs service).1,?_⟩
  intro plain
  refine ⟨fun service => ?_,?_⟩
  · have cli := (runs service).2 (fun json => by
      have h : (RouteEnvelope.env pin l.route).options.json = false := plain
      change (RouteEnvelope.env pin l.route).options.json = true at json
      rw [h] at json
      contradiction)
    simpa only [plain,Bool.false_eq_true,↓reduceIte] using cli
  have v := AnalysisRender.verdict_exact _ _ returned.findings.verdict.witnesses
  obtain ⟨_,_,replay,seen,pair,_,_,_,_,_,_,_,_,integrated,_,_⟩ := agreement
  have price := ((IntegratedRoute.preflight_iff program.base.route).mp integrated.1).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price replay
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,_,_,_,valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  have fits := (Clock.valid_clock _ valid).2
  let pk := ReceiptDetail.packet pin (PinTransport.extend limits) l p r
  let cfg := l.route.val.cfg.settings
  let x := l.route.val.fields.request
  let opts := (Observed.configure (RouteEnvelope.env pin l.route) r.timed.trace).options
  let header := PairedOutput.prefixBytes early l
  let reply := pk.result.reply
  have original := execute_exact image false header opts x cfg p.graphs reply plain v fits
  have guarded := execute_exact image true header opts x cfg p.graphs reply plain v fits
  dsimp only at original guarded
  refine ⟨_,_,original,guarded,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    have settings : Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat
        l.route.val.cfg.deadline.toNat = cfg := by
      unfold cfg Rendering.settings MatchRelG3RawNfa.NativeConfig.settings MatchJSON.settings
      cases l.route.val.cfg.policy.alphabet <;> rfl
  · have bytes := (PairedOutput.old_packet early l p r (PinTransport.earlier limits l)).symm.trans seen
    change (⟨.exit (Publication.code opts reply), header ++
      Rendering.bytes x (Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat
        l.route.val.cfg.deadline.toNat) p.graphs reply opts.json opts.stats opts.phases opts.rendering,
      ByteArray.empty⟩ : Delivery.Seen) = claim at bytes
    rw [settings,plain] at bytes
    exact bytes
  · have seen := (PairedOutput.guarded_packet (pin := pin) early l pk).symm.trans
      (congrArg PairedReceipt.Pair.guardedSeen pair)
    change (⟨.exit (Publication.code opts reply),header ++
      CommandTrace.Guard.frame l.route.val.cfg.policy l.route.val.cfg.cap.toNat
        l.route.val.cfg.deadline.toNat opts x p.graphs reply,
      ByteArray.empty⟩ : Delivery.Seen) = ans.guardedSeen at seen
    unfold CommandTrace.Guard.frame at seen
    have textMode : opts.json = false := plain
    rw [Publication.frame,settings,textMode,Bool.false_or] at seen
    change (⟨.exit (Publication.code opts reply),header ++
      utf (processed true opts x cfg p.graphs reply),ByteArray.empty⟩ : Delivery.Seen) = ans.guardedSeen
    unfold processed
    by_cases more : (opts.stats || reply.verdict.isNone) = true
    · rw [ite_eq_left more] at seen
      rw [ite_eq_left (show (!true || opts.stats || reply.verdict.isNone) = true from more)]
      exact seen
    · rw [ite_eq_right more] at seen
      rw [ite_eq_right (show ¬ (!true || opts.stats || reply.verdict.isNone) = true from more)]
      exact seen

end RegexRel.SourceRelation.Checked.TypedText
