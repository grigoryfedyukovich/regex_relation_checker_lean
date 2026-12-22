module

public import RegexRel.SourceRelation.Checked.ByteWitness

/-! Connect the measured search to the predecessor buffer, the original
operand validator, and both caller continuations. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisSearch

open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open RustSearchMachine (Query Profile)
open RustSearchStorage (nodeAt)
open RustSearchDriver (Report DriverTrace)
open RustSearchFound (RelationTag)
open RustNfaBackend (BackendReport project foundVerdict)
open RustSearchWitness (encode)
open MatchJSON (Settings Phases)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- The provisional product tag belongs to the reached FIFO head. The
independent validation uses the bytes from the predecessor walk. -/
def draft (image : Checked.Image) {q : Query} (worker : Report q)
    (buffer : Option ByteWitness.Buffer) : Option BackendReport :=
  let visits := worker.after.store.nodes.length
  let transitions := worker.after.generated
  match worker.reason with
  | .found _ => do
    let value ← buffer
    let tag ← match q, worker.after.store with
      | .single _, _ => some (some .accepted)
      | .product k l r, store => do
        let node ← nodeAt store (ReconstructionRoute.foundHead store)
        Product.target image.product k l r node.key
    return ⟨.decided,some (foundVerdict q),some value.text,tag,visits,transitions⟩
  | .exhausted => some ⟨.decided,some (!foundVerdict q),none,none,visits,transitions⟩
  | .timeoutHead _ | .timeoutExpansion .. => some ⟨.timeout,none,none,none,visits,transitions⟩
  | .stateLimit .. => some ⟨.stateLimit,none,none,none,visits,transitions⟩

theorem found_node {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (ran : DriverTrace profile cap deadline clock before next worker)
    {word : List Scalar} (found : worker.reason = .found word) :
    let store := worker.after.store
    let head := ReconstructionRoute.foundHead store
    ∃ node, nodeAt store head = some node ∧ RustSearchWitness.ParentWF store ∧
      RustSearchWitness.reconstruct store head = some word ∧
      RustSearchWitness.execute q profile word = some node.key := by
  induction ran with
  | @found before active next used node visit read rebuilt _ =>
    cases RustSearchDriver.Stop.found.inj found
    obtain ⟨actual, reproduced, evaluated⟩ :=
      RustSearchWitness.reconstruct_path profile active.store visit.ready.parents visit.ready.edges next node read
    cases Option.some.inj (reproduced.symm.trans rebuilt)
    dsimp only
    rw [ReconstructionRoute.suffix_head visit]
    exact ⟨node,read,visit.ready.parents,rebuilt,evaluated⟩
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

theorem draft_exact {mir : String} {image : Checked.Image} (admitted : Checked.decode mir = some image)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (ran : DriverTrace profile cap deadline clock before next worker)
    (valid : ∀ word, worker.reason = .found word →
      word ∈ RustSearchFound.witnessLanguage q profile) :
    draft image worker (match worker.reason with
      | .found w => some (ByteWitness.Buffer.ofText (encode w)) | _ => none) =
      some (project profile worker) := by
  cases stop : worker.reason with
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => simp [draft,project,stop]
  | found word =>
    cases q with
    | single graph =>
      have membership := valid word stop
      change word ∈ RustSearchFound.witnessLanguage (.single graph) profile at membership
      have tagged : (RustNfaBackend.replayTag (.single graph) profile word).isSome = true := by
        rw [RustNfaBackend.tag_replay_exact, RustSearchFound.tag_exact]
        exact membership
      cases tag : RustNfaBackend.replayTag (.single graph) profile word with
      | none => simp [tag] at tagged
      | some tagValue =>
        have single : tagValue = .accepted := by
          change ((RustNfaStep.«matches» graph profile.capacity word).bind
            (fun bit => if bit then some RelationTag.accepted else none)) = some tagValue at tag
          cases test : RustNfaStep.«matches» graph profile.capacity word with
          | none => simp [test] at tag
          | some bit => cases bit <;> simp_all
        simp [draft,project,stop,tag,single,ByteWitness.Buffer.ofText]
    | product k l r =>
      obtain ⟨node,read,_,_,sameKey⟩ := found_node ran stop
      have program : Product.decode mir = some image.product := by
        have checked := (Checked.decode_iff.mp admitted).2.1
        unfold Checked.readPrograms at checked
        obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_,bound,checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
        cases Option.some.inj checked
        exact bound
      have tag := Product.target_replay_exact program profile word node.key sameKey
      have present : (RustNfaBackend.replayTag (.product k l r) profile word).isSome = true := by
        rw [RustNfaBackend.tag_replay_exact, RustSearchFound.tag_exact]
        exact valid word stop
      cases selected : Product.target image.product k l r node.key with
      | none => simp [selected,← tag] at present
      | some value =>
        rw [selected] at tag
        simp [draft,project,stop,read,← tag,selected,ByteWitness.Buffer.ofText]

/-- Retain the checked reads and strict parent ordering, in addition to the
exact scalar and byte sequence that will reach the validator. -/
theorem fetched_path {mir cli : String} (image : ByteWitness.Image mir cli)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (ran : DriverTrace profile cap deadline clock before next worker)
    {word : List Scalar} (found : worker.reason = .found word) :
    let store := worker.after.store
    ∃ path, PredecessorArray.trace image.path.reconstruct store = some path ∧
      path.slots.head? = some (ReconstructionRoute.foundHead store) ∧
      (∀ i ∈ path.slots, i < store.nodes.length) ∧ path.slots.Pairwise (· > ·) ∧
      path.slots.getLast? = some 0 ∧ path.letters.toList = word ∧
      ByteWitness.fetch image.path cap worker = some (some (ByteWitness.Buffer.ofText (encode word))) := by
  have reconstructed := (ReconstructionRoute.found_at ran found).2.2.2
  have code : image.path.reconstruct = Reconstruct.canonical := by
    rw [(ReconstructionRoute.decode_iff.mp image.reconstruction).2]
    rfl
  let store := worker.after.store
  have ranArray := PredecessorArray.exact_word image.path.reconstruct store store.nodes.length
    (ReconstructionRoute.foundHead store) #[]
  change (PredecessorArray.trace image.path.reconstruct store).map (·.letters.toList) = _ at ranArray
  rw [code] at ranArray
  change (PredecessorArray.trace Reconstruct.canonical store).map (·.letters.toList) =
    ReconstructionRoute.gather Reconstruct.canonical store store.nodes.length (ReconstructionRoute.foundHead store) []
      at ranArray
  rw [reconstructed] at ranArray
  obtain ⟨path, walked, words⟩ := Option.map_eq_some_iff.mp ranArray
  rw [← code] at walked
  have bounds := PredecessorArray.bounds image.path.reconstruct store.nodes.toArray store.nodes.length
    (ReconstructionRoute.foundHead store) #[] walked
  obtain ⟨_,_,parents,_,_⟩ := found_node ran found
  have order := PredecessorArray.ordered image.path.reconstruct store parents store.nodes.length
    (ReconstructionRoute.foundHead store) #[] walked
  exact ⟨path,walked,bounds.1,by simpa using bounds.2.1,order.1,order.2.2,words,
    by simpa [found] using ByteWitness.fetch_exact image ran⟩

/-- Execute the owned unary or product loop obtained from the library
image. Generate the checked row sequence from that run's clock supply. -/
def observe {mir : String} (pipeline : Pipeline.Program mir) (built : Prepared)
    (cap deadline : Nat) (events : List Clock.Event) : Option (Observed.Run built) := do
  let timed ← Clock.run events (Pipeline.workers pipeline built.query built.profile cap deadline)
  let input := RelationEvidence.inputFor built cap deadline timed.trace.clock
  let rows ← RelationEvidence.emit input
  guard (rows.filterMap Observed.pollOf == Observed.pollsOf timed.trace)
  let _ ← RelationEvidence.check input rows
  return ⟨timed,rows⟩

theorem observe_exact {mir : String} (pipeline : Pipeline.Program mir) (built : Prepared)
    (cap deadline : Nat) (events : List Clock.Event) (safe : Resource.prepareCheck cap built = true) :
    observe pipeline built cap deadline events =
      Observed.inspect pipeline.base.image built cap deadline events := by
  have same : Pipeline.workers pipeline built.query built.profile cap deadline =
      Checked.execute pipeline.base.image built.profile cap deadline :=
    funext fun clock => Pipeline.workers_agree pipeline built cap deadline clock safe
  simp only [observe,Observed.inspect,same]
  congr 1
  funext timed
  congr 1
  funext rows
  by_cases matched : rows.filterMap Observed.pollOf = Observed.pollsOf timed.trace <;> simp [guard,matched]

def finish {mir cli : String} (worker : Checked.Image) (image : ByteWitness.Image mir cli)
    (viaCLI : Bool) (header : ByteArray) (args : List String) (request : Request)
    (settings : Settings) (built : Prepared) (cap : Nat) (seen : Observed.Run built) :
    Option ReportContinuation.Exit := do
  let buffer ← ByteWitness.fetch image.path cap seen.timed.worker
  let raw ← draft worker seen.timed.worker buffer
  ByteWitness.run image viaCLI header args request settings built raw buffer seen.timed.trace.phases

theorem finish_exact {mir cli : String} {worker : Checked.Image} (admitted : Checked.decode mir = some worker)
    (image : ByteWitness.Image mir cli) (header : ByteArray) (args : List String)
    (request : Request) (settings : Settings) (built : Prepared) {cap deadline : Nat}
    {events : List Clock.Event} {seen : Observed.Run built}
    (positive : 0 < cap) (room : cap * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax)
    (observed : Observed.inspect worker built cap deadline events = some seen) :
    let reply := project built.profile seen.timed.worker
    let fields := ReportReturn.measuredFields request settings built reply seen.timed.trace.phases
    finish worker image false header args request settings built cap seen =
      some (.direct (.ok (reply,fields))) ∧
    finish worker image true header args request settings built cap seen =
      some (.publish reply fields 99) := by
  obtain ⟨_, ran, _, branch, valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  have refines := worker_refines admitted built.query
  obtain ⟨actual, initial, exec, _, _, _, _, trace⟩ :=
    Worker.terminates refines built.profile cap deadline MatchRelG3CliEndpoint.wordMax
      seen.timed.trace.clock positive room
  have same := Option.some.inj (exec.symm.trans ran)
  subst actual
  have witness := fun word found =>
    (Worker.found_minimum refines built.profile cap deadline seen.timed.trace.clock
      positive seen.timed.worker ran word found).1
  have projected := validation_projects built.profile seen.timed.worker witness
  have exactDraft := draft_exact admitted trace witness
  have post := fun viaCLI => ReportReturn.measured_exact image.caller.caller.returns viaCLI
    request settings built seen.timed valid branch projected
  have bridge (viaCLI : Bool) :
      finish worker image viaCLI header args request settings built cap seen =
        ByteWitness.measured image viaCLI header args request settings built cap seen.timed := by
    rw [finish,ByteWitness.measured,ByteWitness.fetch_exact image trace]
    simp only [Bind.bind,Option.bind_some,ByteWitness.draft_exact]
    cases stop : seen.timed.worker.reason <;>
      simp only [stop] at exactDraft ⊢ <;> rw [exactDraft] <;> rfl
  rw [bridge false,bridge true,
    ByteWitness.measured_exact image false header args request settings built cap deadline 0 _ trace,
    ByteWitness.measured_exact image true header args request settings built cap deadline 0 _ trace]
  simp only [AnalysisValidatorFormat.measured_exact, ReportContinuation.measured,
    ReceiverSelection.at_report, post, Bind.bind, Option.bind_some]
  exact ReportContinuation.accepted_report_owner image.caller.caller header args _ _

/-- Both callers return the same report from this checked stop. A found
witness additionally records its exact path and original-text classification. -/
structure Certified {mir cli : String} (pipeline : Pipeline.Program mir) (image : ByteWitness.Image mir cli)
    (header : ByteArray) (args : List String) (request : Request) (cfg : MatchRelG3RawNfa.NativeConfig)
    (input : RegexScalarCodec.QueryInput) (built : Prepared) (events : List Clock.Event) (seen : Observed.Run built)
    (reply : BackendReport) : Prop where
  eventPrefix : events = seen.timed.trace.events ++ seen.timed.remaining
  actual : Pipeline.workers pipeline built.query built.profile cfg.cap.toNat cfg.deadline.toNat
    seen.timed.trace.clock = some seen.timed.worker
  firstStop : PollPrefix seen.timed.trace.clock cfg.deadline.toNat 0 seen.timed.worker.after.observations
    (Stop.timedOut seen.timed.worker.reason)
  driver : ∃ initial, DriverTrace built.profile cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock
    initial 0 seen.timed.worker
  validation : ∃ buffer raw trace,
    ByteWitness.fetch image.path cfg.cap.toNat seen.timed.worker = some buffer ∧
    draft pipeline.base.image seen.timed.worker buffer = some raw ∧
    ByteWitness.validate image built raw buffer = some trace ∧ trace.result = .ok reply ∧
    ∀ word, seen.timed.worker.reason = .found word →
      OriginalValidation.Classification input (encode word) trace
  predecessor : ∀ word, seen.timed.worker.reason = .found word →
    ∃ path, PredecessorArray.trace image.path.reconstruct seen.timed.worker.after.store = some path ∧
      path.slots.head? = some (ReconstructionRoute.foundHead seen.timed.worker.after.store) ∧
      (∀ i ∈ path.slots, i < seen.timed.worker.after.store.nodes.length) ∧ path.slots.Pairwise (· > ·) ∧
      path.slots.getLast? = some 0 ∧ path.letters.toList = word ∧
      ByteWitness.fetch image.path cfg.cap.toNat seen.timed.worker = some (some (ByteWitness.Buffer.ofText (encode word)))
  direct : finish pipeline.base.image image false header args request cfg.settings built cfg.cap.toNat seen =
    some (.direct (.ok (reply,ReportReturn.measuredFields request cfg.settings built reply seen.timed.trace.phases)))
  caller : finish pipeline.base.image image true header args request cfg.settings built cfg.cap.toNat seen =
    some (.publish reply (ReportReturn.measuredFields request cfg.settings built reply seen.timed.trace.phases) 99)
  model : reply = RelationModel.evaluate built cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock
  original : RelationModel.Complete cfg.policy request built cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock reply
  certificate : ∀ word tag,
    (reply.witness.map RustSearchWitness.decode = some word ∧ reply.relation = some tag) ↔
      RelationModel.Fit built.profile cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock ∧
      word ∈ Request.target cfg.policy request ∧
      (∀ other ∈ Request.target cfg.policy request, RustSearchOrder.Shortlex word other) ∧
      RegexWitnessCertificate.TagMeaning input word tag

theorem certified {mir cli : String} (pipeline : Pipeline.Program mir) (image : ByteWitness.Image mir cli)
    (header : ByteArray) (args : List String) (request : Request) (cfg : MatchRelG3RawNfa.NativeConfig)
    (rs : RustNfaArena.Resources) {input : RegexScalarCodec.QueryInput} {built : Prepared}
    {events : List Clock.Event} {seen : Observed.Run built}
    (positive : 0 < cfg.cap.toNat) (safe : Resource.prepareCheck cfg.cap.toNat built = true)
    (parsed : RelationModel.parse cfg.policy request = .ok input)
    (prepared : RegexAbsenceCertificate.prepare rs input = some built)
    (observed : observe pipeline built cfg.cap.toNat cfg.deadline.toNat events = some seen) :
    Certified pipeline image header args request cfg input built events seen (project built.profile seen.timed.worker) := by
  rw [observe_exact pipeline built _ _ events safe] at observed
  have room := Resource.preflight_implies_transition_room cfg.cap.toNat built safe
  obtain ⟨eventsExact, ran, _, _, _⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  have owned := (Pipeline.workers_agree pipeline built cfg.cap.toNat cfg.deadline.toNat
    seen.timed.trace.clock safe).trans ran
  have refines := worker_refines pipeline.base.worker built.query
  obtain ⟨actual, initial, finished, _, _, _, _, trace⟩ :=
    Worker.terminates refines built.profile cfg.cap.toNat cfg.deadline.toNat MatchRelG3CliEndpoint.wordMax
      seen.timed.trace.clock positive room
  have same := Option.some.inj (finished.symm.trans ran)
  subst actual
  have first := Worker.first_clock_stop refines built.profile cfg.cap.toNat cfg.deadline.toNat
    seen.timed.trace.clock positive _ ran
  have typed := (Worker.typed_exact refines built.profile cfg.cap.toNat cfg.deadline.toNat
    seen.timed.trace.clock positive).symm.trans ran
  let reply := project built.profile seen.timed.worker
  have model : reply = RelationModel.evaluate built cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock := by
    simp [RelationModel.evaluate,typed,reply]
  have released : RelationModel.release cfg.policy rs request cfg.cap.toNat cfg.deadline.toNat
      seen.timed.trace.clock = .ok reply :=
    RelationModel.release_ok_iff.mpr ⟨input,built,parsed,prepared,model.symm⟩
  have wide : 1 ≤ cfg.policy.wordMax := by
    change 1 ≤ (2^64 - 1 : Nat)
    decide
  have repeatFits : cfg.policy.maxRepeat ≤ cfg.policy.wordMax := by
    have bound := cfg.repeatLimit.toNat_lt
    change cfg.repeatLimit.toNat ≤ 2^64 - 1
    omega
  obtain ⟨q,b,hq,hb,complete⟩ := RelationModel.release_complete wide repeatFits released
  cases Except.ok.inj (hq.symm.trans parsed)
  cases Option.some.inj (hb.symm.trans prepared)
  obtain ⟨direct,caller⟩ := finish_exact pipeline.base.worker image header args request cfg.settings built
    positive room observed
  refine ⟨eventsExact,owned,first,⟨initial,trace⟩,?_,fun _ found => fetched_path image trace found,
    direct,caller,model,complete,RelationModel.certificate_iff complete prepared⟩
  let buffer := match seen.timed.worker.reason with | .found word => some (ByteWitness.Buffer.ofText (encode word)) | _ => none
  have bytes := ByteWitness.fetch_exact image trace
  have witness := fun word found =>
    (Worker.found_minimum refines built.profile cfg.cap.toNat cfg.deadline.toNat seen.timed.trace.clock
      positive seen.timed.worker ran word found).1
  have drafted := draft_exact pipeline.base.worker trace witness
  have over : ByteWitness.withWitness reply buffer = reply := by
    cases found : seen.timed.worker.reason <;>
      simp [ByteWitness.withWitness,reply,buffer,project,found,ByteWitness.Buffer.ofText]
  let validator := image.caller.caller.returns.validator
  have checked : OriginalValidation.validate validator built reply = some (.ok reply) := by
    rw [OriginalValidation.validate_exact,WitnessReplay.validate_prepared_exact,
      ReportReturn.validate_return_stable (validation_projects built.profile seen.timed.worker witness)]
  obtain ⟨validation, actual, returned⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨buffer,reply,validation,bytes,drafted,?_,returned,?_⟩
  · rw [ByteWitness.validate_exact,AnalysisValidatorFormat.validate_exact,over]
    exact actual
  · intro word found
    exact OriginalValidation.classified validator prepared (by simp [reply,project,found]) actual

end RegexRel.SourceRelation.Checked.AnalysisSearch
