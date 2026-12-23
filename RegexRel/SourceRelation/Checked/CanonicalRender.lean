module

public import RegexRel.SourceRelation.Checked.AnalysisRenderedReport
public import RegexRel.SourceRelation.Checked.CanonicalPhases

/-! Publication borrows the reached typed report. The ordinary path runs
the checked Serde callbacks, rendering-time patch, total patch and line feed.
The admitted source edit changes the compact text marker selection. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalRender

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open MatchRelA4ReportLeaves (timingFields)

inductive Mode {pin : Canonical.Capture} (command : CommandTrace.Program pin) where
  | original
  | guarded (candidate : PinDelta.Candidate pin) (program : GuardSites.Program)
      (bound : GuardSites.decode command.cli candidate.cli = some program)

def loadGuard {pin : Canonical.Capture} (command : CommandTrace.Program pin)
    (before main cli library : String) : Option (Mode command) := do
  let candidate ← PinDelta.load pin before main cli library
  match h : GuardSites.decode command.cli candidate.cli with
  | none => none
  | some program => some (.guarded candidate program h)

def Mode.repaired {pin : Canonical.Capture} {command : CommandTrace.Program pin} : Mode command → Bool
  | .original => true
  | .guarded .. => true

structure Program {pin : Canonical.Capture} (command : CommandTrace.Program pin) where
  image : AnalysisRenderedReport.Image pin.mir command.cli
  mode : Mode command

def load {pin : Canonical.Capture} (command : CommandTrace.Program pin)
    (mode : Mode command) : Option (Program command) := do
  let image ← AnalysisRenderedReport.decode pin.mir command.cli
  return ⟨image,mode⟩

def bytes (repaired : Bool) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport) : ByteArray :=
  if repaired && !opts.json && !opts.stats && reply.verdict.isSome then
    MatchCLI.utf (Rendering.heading x reply)
  else Rendering.bytes x cfg b reply opts.json opts.stats opts.phases opts.rendering

def text {pin : Canonical.Capture} {command : CommandTrace.Program pin}
    (kind : Mode command) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport) (total : Nat) : Option ByteArray :=
  match kind with
  | .original => RenderSites.textCall04 command.physical.program opts x cfg b reply total
  | .guarded _ p _ => GuardSites.textCall p.predicate p.source.text opts x cfg b reply total

def script {pin : Canonical.Capture} {command : CommandTrace.Program pin}
    (kind : Mode command) (opts : Publication.Options) (reply : BackendReport) (frame : ByteArray) :
    Emit.Script :=
  match kind with
  | .original => Delivery.script command.delivery opts reply frame
  | .guarded _ p _ => GuardSites.script p opts reply frame

theorem script_exact {pin : Canonical.Capture} {command : CommandTrace.Program pin}
    (kind : Mode command) (opts : Publication.Options) (reply : BackendReport) (frame : ByteArray) :
    script kind opts reply frame = Publication.script opts reply frame := by
  cases kind
  · exact Delivery.script_exact command.delivery opts reply frame
  · exact GuardSites.script_exact ‹_› opts reply frame

/-- Source-level formatter execution. The JSON draft comes from the report
borrow, followed by ordered edits with the reached timings and one LF.
Text instructions read the same report. The returned byte array precedes
the external stdout call. -/
def frame {pin : Canonical.Capture} {command : CommandTrace.Program pin}
    (p : Program command) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport) (fields : AuxRoute.ReportFields) :
    Option ByteArray := do
  let time ← AnalysisRender.timings fields opts.rendering
  if opts.json then
    let draft ← (RenderDerive.serialize p.image.deriveCode JsonOut.collect fields).toOption
    let .ready rendered _ ← RenderContinuation.execute p.image.route.rendering.code
      p.image.route.rendering.returnCode.code ByteArray.empty 99 (.ok draft.toUTF8) time | none
    return rendered
  else text p.mode cfg opts x b reply time.newTotal

variable {pin : Canonical.Capture} {command : CommandTrace.Program pin}

theorem frame_exact (p : Program command) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport)
    (verdict : OutcomeReport.verdict x reply = Publication.status reply.verdict)
    (fit : MatchJSON.Fits128 opts.phases opts.rendering) :
    frame p cfg opts x b reply (ReportReturn.measuredFields x cfg b reply opts.phases) =
      some (bytes p.mode.repaired cfg opts x b reply) := by
  let fields := ReportReturn.measuredFields x cfg b reply opts.phases
  have typed : fields.baseTimings = timingFields opts.phases 0 (MatchJSON.sum opts.phases 0) := rfl
  have time := AnalysisRender.timings_exact fields opts.phases opts.rendering _ typed fit
  change frame p cfg opts x b reply fields = _
  unfold frame
  simp only [time,Bind.bind,Option.bind_some]
  cases mode : opts.json with
  | true =>
    simp only [↓reduceIte]
    have draft := RenderDerive.serializer_collect p.image.deriveCode fields _
      (RenderDerive.draft_exact p.image.deriveCode x cfg b reply opts.phases verdict)
    rw [draft]
    simp only [Except.toOption,Option.bind_some,
      AnalysisRender.json_edits p.image.route ByteArray.empty x cfg b reply opts.phases opts.rendering]
    simp [bytes,mode]
    cases opts.stats <;> rfl
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    cases kind : p.mode with
    | original =>
      simp only [text,command.physical.exactCode]
      rw [RenderSites.text_call04]
      unfold bytes Mode.repaired
      simp only [mode,Bool.not_false,Bool.and_true,Bool.true_and,Rendering.bytes]
      cases o : opts.stats <;> cases v : reply.verdict <;> rfl
    | guarded candidate g binding =>
      simp only [text,GuardSites.canonical_program binding,GuardSites.canonical]
      rw [GuardSites.text_call]
      unfold bytes Mode.repaired
      simp only [mode,Bool.not_false,Bool.and_true,Bool.true_and,Rendering.bytes]
      cases o : opts.stats <;> cases v : reply.verdict <;> rfl

theorem detailed_exact (p : Program command) (cfg : MatchJSON.Settings)
    (opts : Publication.Options) (x : Request) (b : Prepared) (reply : BackendReport)
    (plain : opts.json = false) (detail : opts.stats || reply.verdict.isNone) :
    bytes p.mode.repaired cfg opts x b reply =
      MatchCLI.utf ((Rendering.heading x reply ++ Rendering.statistics cfg b reply) ++
        (MatchText.timing opts.phases opts.rendering ++ ['\n'])) := by
  have showFooter : (!opts.stats && reply.verdict.isSome) = false := by
    cases hs : opts.stats <;> cases hv : reply.verdict <;> simp_all
  unfold bytes
  simp only [plain,Bool.not_false,Bool.and_true,Bool.and_assoc,showFooter,Bool.and_false,
    Bool.false_eq_true,↓reduceIte]
  rw [Rendering.bytes,Rendering.detailed _ _ _ _ _ _ _ detail]
  rfl

theorem compact_original (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport)
    (plain : opts.json = false) (concise : opts.stats = false)
    (decided : reply.verdict.isSome = true) :
    bytes false cfg opts x b reply = MatchCLI.utf (Rendering.heading x reply) ↔
      MatchText.Absent MatchText.slot (Rendering.heading x reply) := by
  simp only [bytes,Bool.false_and,Bool.false_eq_true,↓reduceIte,Rendering.bytes,plain,concise]
  change MatchCLI.utf (Rendering.text x cfg b reply false opts.phases opts.rendering) = _ ↔ _
  rw [MatchCLI.utf_inj,Rendering.compact _ _ _ _ _ _ decided]

theorem compact_guarded (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport)
    (plain : opts.json = false) (concise : opts.stats = false)
    (decided : reply.verdict.isSome = true) :
    bytes true cfg opts x b reply = MatchCLI.utf (Rendering.heading x reply) := by
  simp [bytes,plain,concise,decided,MatchCLI.utf]

theorem json_exact (m : Bool) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (reply : BackendReport) (json : opts.json = true) :
    bytes m cfg opts x b reply =
      MatchCLI.utf (Rendering.prettyJSON x cfg b reply opts.phases opts.rendering) := by
  simp [bytes,json,Rendering.bytes,MatchCLI.utf]

theorem heading_lf (x : Request) (r : BackendReport) :
    ∃ front, Rendering.heading x r = front ++ ['\n'] := by
  unfold Rendering.heading
  by_cases unknown : r.verdict.isNone = true
  · rw [ite_eq_left unknown]
    let msg := "reason: " ++ (Rendering.diagnostic x r).2
    change ∃ front, _ ++ MatchJSON.lit (msg ++ "\n") = front ++ ['\n']
    simp only [MatchJSON.lit,String.toList_append,← List.append_assoc]
    exact ⟨_,rfl⟩
  · rw [ite_eq_right unknown,List.append_nil]
    cases h : r.witness <;> simp only [List.append_nil,← List.append_assoc] <;> exact ⟨_,rfl⟩

/-- Every reached format has a single formatter-supplied terminal LF,
even when the original compact edit reaches a marker in the witness. -/
theorem final_lf (m : Bool) (cfg : MatchJSON.Settings) (opts : Publication.Options)
    (x : Request) (b : Prepared) (r : BackendReport) :
    ∃ front, bytes m cfg opts x b r = MatchCLI.utf (front ++ ['\n']) := by
  cases mode : opts.json with
  | true =>
    rw [json_exact _ _ _ _ _ _ mode,Rendering.prettyJSON,MatchJSON.line_end,MatchJSON.assembled]
    simp only [← List.cons_append,← List.append_assoc]
    exact ⟨_,rfl⟩
  | false =>
    by_cases footer : (opts.stats || r.verdict.isNone) = true
    · have skip : (!opts.stats && r.verdict.isSome) = false := by
        cases hs : opts.stats <;> cases hv : r.verdict <;> simp_all
      unfold bytes
      simp only [mode,Bool.not_false,Bool.and_true,Bool.and_assoc,skip,Bool.and_false,
        Bool.false_eq_true,↓reduceIte,Rendering.bytes,Rendering.detailed _ _ _ _ _ _ _ footer,
        ← List.append_assoc]
      exact ⟨_,rfl⟩
    · obtain ⟨front,heading⟩ := heading_lf x r
      unfold bytes
      rw [mode]
      split
      · exact ⟨front,congrArg MatchCLI.utf heading⟩
      · change ∃ front, MatchCLI.utf (Rendering.text x cfg b r opts.stats opts.phases opts.rendering) = _
        rw [Rendering.text,ite_eq_right footer,heading,MatchText.finishText,MatchText.replace_end
          MatchText.slot_ne MatchText.no_lf]
        exact ⟨_,rfl⟩

/-- Both numeric edits select their actual field even if arbitrary text
quoted in the report contains either field name. The second edit sees
the exact bytes produced by the first, including any width change. -/
theorem json_patch_order (cfg : MatchJSON.Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (phases : MatchJSON.Phases) (ms : Nat) :
    let head := Rendering.prefixJSON x cfg b r phases
    let tail := AnalysisRender.draftTail cfg
    let old := MatchJSON.sum phases 0
    let total := MatchJSON.sum phases ms
    let utf := MatchCLI.utf
    JsonOut.edit "rendering_ms" 0 ms (utf (MatchJSON.assembled head 0 old tail)) =
      some (.ok (utf (MatchJSON.assembled head ms old tail))) ∧
    JsonOut.edit "total_ms" old total (utf (MatchJSON.assembled head ms old tail)) =
      some (.ok (utf (MatchJSON.assembled head ms total tail))) := by
  dsimp only
  refine ⟨?_,?_⟩
  · exact JsonOut.edit_split _ _ _ _ _ (Rendering.prefixJSON x cfg b r phases).safe.1
  · simp only [MatchJSON.separate_total]
    exact JsonOut.edit_split _ _ _ _ _ (MatchJSON.safe_to_total _ _)

end RegexRel.SourceRelation.Checked.CanonicalRender
