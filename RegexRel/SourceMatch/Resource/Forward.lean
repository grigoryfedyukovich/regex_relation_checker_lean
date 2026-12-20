module

public import RegexRel.SourceMatch.Resource.ForwardBudget
public import RegexRel.SourceMatch.PublishBound
public import RegexRel.SourceMatch.EpsilonCost
public import RegexRel.RustCostedCompileAndMatch

/-! Resource-qualified canonical forward NFA publication, conditional on the
existing pin, argument, configuration, clock and renderer contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustParserRecursive (Parsed)
open RustNfaArena (Nfa Resources edgeCount)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelC1ReverseSeed (intervalBytes)
open MatchRelG3MeterWidths (DurationReading)
open MatchRelC3Timed (Invocation)

def forwardWorker (input : Input) (t : Public.Time) (cfg : NativeConfig)
    (tree : Parsed) (r : Receipt) : Invocation :=
  Public.invocation (graphResources tree) t.worker cfg r.analysis.graph input.subject

/-- During one arena relocation the charge includes every resident arena row,
the old and new storage and a pending owned label. The worker phase
additionally retains the finished arena's payload. -/
structure ForwardStorage (cfg : NativeConfig) (input : Input) (tree : Parsed)
    (g : Nfa) : Prop where
  states : g.states.length = (planFor tree).states
  edges : edgeCount g.states = (planFor tree).edges
  buildFrames : ∀ expr depth, Build.Active tree.expr expr depth → depth ≤ (planFor tree).depth
  arena : ∃ finished : MatchRelC2Compile.Trace.Fragment (graphResources tree),
    finished.graph = g ∧
    (∀ snapshot ∈ finished.storage.history.snapshots,
      Build.Growth snapshot ∧ Build.payload snapshot ≤ Build.plannedBytes (graphResources tree) tree) ∧
    ∀ old ∈ finished.storage.history.snapshots, ∀ new ∈ finished.storage.history.snapshots,
      ∀ label, RustNfaArena.labelAdmitted label = true →
        Build.payload old + Build.payload new + intervalBytes * label.val.length ≤ builderBytes tree
  closure : ∀ initial : Epsilon.Initial, (∀ id ∈ initial.iter, id < g.states.length) →
    ∃ ids,
      (Epsilon.call g (planFor tree).states initial).result = some ids ∧
      Epsilon.Accounting (planFor tree).states ids
        (Epsilon.call g (planFor tree).states initial).trace
  joint : Build.payload g.states + workerBytes cfg input.subject (planFor tree).states ≤
    builderBytes tree + workerBytes cfg input.subject (planFor tree).states

theorem ForwardStorage.ofBuild {input : Input} {cfg : NativeConfig} {tree : Parsed} {g : Nfa}
    (parsed : ParserSites.parse cfg.policy input.pattern = .ok tree)
    (e : Build.Evidence (graphResources tree) input.pattern tree g)
    (wf : RustNfaArena.NfaWF (graphResources tree) g) :
    ForwardStorage cfg input tree g := by
  obtain ⟨done, _, same, bounds⟩ := e.capacity
  refine ⟨e.states, e.edges, ?_, ⟨done,same,bounds,?_⟩, ?_, ?_⟩
  · intro expr depth path
    have admitted := (MatchRelG3RawNfa.native_parse_sound cfg input.pattern tree parsed).1
    have live := (path.bounds admitted).2
    have nonempty := Build.depth_pos MatchRelG3CliEndpoint.wordMax expr
    change depth + (RustNfaCompile.plan MatchRelG3CliEndpoint.wordMax expr).depth ≤
      (planFor tree).depth + 1 at live
    omega
  · intro old ho new hn label valid
    exact Build.relocation (bounds old ho).2 (bounds new hn).2 valid
  · intro initial valid
    obtain ⟨ids, ran, _, _, _, counted, _⟩ :=
      Epsilon.closure_checked (slots := (planFor tree).states) wf e.states.le initial valid
    refine ⟨ids, ran, ?_⟩
    simpa only [show g.states.length = (planFor tree).states from e.states] using counted
  · apply Nat.add_le_add_right
    have fits := Build.payload_bound wf.toArenaWF e.states.le e.edges.le
    change Build.payload g.states ≤ Build.plannedBytes (graphResources tree) tree at fits
    exact fits.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right ..))

/-- Metered compiler work includes the repeated preflight scans as well as
the inner construction. The meter and captured builder agree on their graph. -/
theorem forward_compile_work {tree : Parsed} {g : Nfa}
    (built : Build.run (graphResources tree) tree = some g) :
    let work := RustCostedCompileAndMatch.compileCost (graphResources tree) tree.expr
    work.result = some g ∧
      work.work ≤ RustCostedCompileAndMatch.compileBudget (graphResources tree) tree.expr := by
  have compiled := (Build.fromExpr_eq Build.witness (graphResources tree) tree.expr).symm.trans built
  have meter := RustCostedCompileAndMatch.compile_cost_contract (graphResources tree) tree.expr
  exact ⟨meter.1.trans compiled, meter.2⟩

theorem worker_charges {n : Nat} {report : RustNfaMatch.Report}
    (h : MatchExactAdmission.Charges n report) :
    report.polls ≤ n ∧ report.transitions ≤ n ∧ report.polls + 1 ≤ n + 1 := by
  cases stop : report.stop <;> simp only [MatchExactAdmission.Charges, stop] at h <;> omega

variable {I S : Type} {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {input : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {cfg : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat}
  {t : Public.Time} {tree : Parsed}

/-- The required graph slots and bytes come from preflight. The reserve
also applies to a capped or timed-out report. A sufficient cap and timely
polls give a definitive decision on the same receipt. -/
theorem forward_match_reserve_sound
    (pin : ProcessPin.load files = some p)
    (ordinary : Argv.Ordinary svc args input)
    (startup : Config.startup input fs fmt = .ok (cfg, header))
    (selection : input.options.selection = defaultSelection)
    (prepared : prepare cfg input.pattern input.subject = .ok tree)
    (time : t.Valid input.subject.length)
    (rendered : DurationReading ns) :
    ∃ r report out o,
      Publish.Published files (planFor tree).states (planFor tree).edges t ns
        svc args input fs fmt cfg header r ∧
      ForwardStorage cfg input tree r.analysis.graph ∧
      NfaEvidence files.builtin.publicFiles.nfa binary (Edges.packed false) Public.collisions
        (forwardWorker input t cfg tree r) 64 report out o ∧
      NfaReserve.Bound (forwardWorker input t cfg tree r) Public.collisions report out ∧
      NfaReserve.peak (forwardWorker input t cfg tree r) =
        workerBytes cfg input.subject (planFor tree).states ∧
      out.live.report.raw = r.analysis.raw ∧ o = r.validator ∧
      report.polls ≤ scalarSlots input.subject ∧ report.transitions ≤ scalarSlots input.subject ∧
      o.visits ≤ scalarSlots input.subject ∧
      ((scalarSlots input.subject + 1 ≤ cfg.cap.toNat) →
        (∀ i < scalarSlots input.subject, MatchSource.clock t.worker i < cfg.deadline.toNat) →
        let a := Publish.answer input fs (planFor tree).states (planFor tree).edges t ns r
        (MatchCLI.status a = .yes ∨ MatchCLI.status a = .no) ∧
        (MatchCLI.status a = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
        (MatchCLI.status a = .no ↔ ¬ Public.Member cfg input.pattern input.subject)) := by
  have domain := prepare_domain prepared time
  obtain ⟨_, parsed, numStates, numEdges, width⟩ := prepare_ok.mp prepared
  have admitted := (Parse.on_success _ _ _ ((Parse.run_ok ..).mpr parsed)).grammar
  obtain ⟨r,pub,_⟩ :=
    match_process_source_qualified (states := (planFor tree).states) (edges := (planFor tree).edges)
      pin ordinary startup domain admitted rendered
  have sameTree := Except.ok.inj (pub.detail.ideal.1.symm.trans parsed)
  have built := sameTree ▸ pub.detail.oriented.build
  have wf := pub.detail.oriented.valid
  have storage := ForwardStorage.ofBuild parsed built wf
  let x := forwardWorker input t cfg tree r
  have env : NfaReserve.Envelope (graphResources tree) x :=
    ⟨wf, wf.stateSlots, (storage.states.symm ▸ numStates), (storage.edges.symm ▸ numEdges), width,
      cfg.cap.toNat_lt, cfg.deadline.toNat_lt, time.duration⟩
  have gate := BuiltinPin.nfa_bound (ProcessPin.builtin_bound pin)
  obtain ⟨report,out,o,e,bound,_⟩ := NfaReserve.source gate env Public.collisions false
  have methods := NfaPin.methods_linked gate binary_valid
    (Edges.packed_valid env.wf false) (graphResources tree).stateSlots
  have executed := e.executed
  rw [NfaPin.sourceWorker, methods.1, Option.map_some] at executed
  have validated := e.validation
  rw [NfaPin.validate, methods.1, Option.bind_some] at validated
  have observed : Validator.run (Edges.methods binary (Edges.packed false)) x.graph x.slots x.subject =
      some o := by
    unfold Validator.run
    rw [validated] <;> rfl
  have agreed := (Validator.run_validate env.wf env.slots _ methods.2 x.subject).symm.trans observed
  have replay := pub.detail.model.2.2.replay
  rw [MatchRelA4.replayImage_eq] at replay
  have sameValidator := Option.some.inj (agreed.symm.trans replay)
  have fired := pub.detail.worker
  rw [selection,Publish.direct] at fired
  change (Timed.run (Seen.calls Public.collisions) (Edges.methods binary (Edges.packed false)) x
    ).toOption.map (·.live.report.raw) = some r.analysis.raw at fired
  rw [Option.some.inj executed] at fired
  have charges := worker_charges e.exactStop.charges
  have peak : NfaReserve.peak x = workerBytes cfg input.subject (planFor tree).states := by
    unfold NfaReserve.peak workerBytes Seen.limit workerKeys
    rw [show x.graph.states.length = (planFor tree).states from storage.states]
    simp [x, forwardWorker, Public.invocation, scalarSlots, String.length_toList]
  refine ⟨r,report,out,o,pub,storage,e,bound,peak,Option.some.inj fired,sameValidator, ?_, ?_, ?_,?_⟩
  · exact charges.1
  · exact charges.2.1
  · exact e.cursor.scalarBound
  · intro cap timely
    rw [scalarSlots, String.length_toList] at cap timely
    have fit := Builtin.sufficient pub.detail.model pub.detail.args cap timely
    exact ⟨pub.decision.1.mpr fit, pub.decision.2.1.trans (and_iff_right fit),
      pub.decision.2.2.1.trans (and_iff_right fit)⟩

end RegexRel.SourceMatch.Resource
