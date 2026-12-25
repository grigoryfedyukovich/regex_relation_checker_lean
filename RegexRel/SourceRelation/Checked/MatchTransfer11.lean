module

public import RegexRel.SourceRelation.Checked.CommandMatch
public import RegexRel.SourceRelation.Checked.CommandPin
public import RegexRel.SourceMatch.Trust.Handoff11

/-! Connect the captured Match analyzer to the graph and refusal reached by
the allocation journal. A denial during preparation has no analyzer handoff. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.MatchTransfer11

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa)
open RustParserRecursive (Parsed)
open LiveBuild (Receipt Built)
open Command42 (Certificate MatchHost MatchReadings measureMatch matchAfter)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

variable {pin : Canonical.Capture}

abbrev Validator := BudgetRun11.Validation (Option Nfa) →
  Except String (BudgetRun11.Report (Option Nfa))

def services (c : Certificate pin) (validate : Validator) : BudgetRun11.Services (Option Nfa) :=
  ⟨fun e => Compiler.fromExpr (ParserClassTimeline.compiler c.matcher.live.parser.parser)
    (ArenaPlan.reserve (⟨e,0⟩ : Parsed)) (RustParserAnchors.eraseAnchors e),validate⟩

theorem graph (c : Certificate pin) (validate : Validator) {b : Built}
    (built : Build.run (ArenaPlan.reserve b.tree) b.tree = some b.graph) :
    (services c validate).compile b.tree.expr = some b.graph := by
  have compiler := c.matcher.live.parser.parser.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  rw [Build.run_eq] at built
  change Compiler.fromExpr (ParserClassTimeline.compiler c.matcher.live.parser.parser)
    (ArenaPlan.reserve b.tree) (RustParserAnchors.eraseAnchors b.tree.expr) = some b.graph
  unfold ParserClassTimeline.compiler
  rw [Compiler.from_expr_exact compiler]
  exact built

def runUsing (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (id : Nat) (validate : Validator) : Option (Handoff11.View (Option Nfa)) :=
  let t := host.clock
  let samples : BudgetRun11.Ticks := ⟨t.read 0,t.read 1,t.read 2,t.read 3⟩
  (Handoff11.execute c.matcher.live.guards c.callers.analyzers (services c validate) cfg id samples
    (Handoff11.arguments (.empty text) (some input))).map Handoff11.observe

theorem runUsing_exact (c : Certificate pin) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) (r : MatchReadings) (id : Nat) (validate : Validator) :
    runUsing c cfg text input host id validate = some
      (Handoff11.target (services c validate) id (some input)
        (Guarded.prepare cfg (.empty text) (r.time host.clock).measured.buildMs)) := by
  dsimp only [runUsing]
  rw [Handoff11.execute_exact, Option.map_some, Handoff11.model_target]
  rfl

def front (c : Certificate pin) (cfg : NativeConfig) (text : String) (host : MatchHost) :=
  Match42.front c.matcher.live (Match42.parserLimits host.limits) host.bytes
    (Match42.policy cfg host.bytes) cfg text

def atFront (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (id : Nat) (validate : Validator) : Option (Handoff11.View (Option Nfa)) :=
  match (front c cfg text host).output with
  | .error _ => none
  | .ok _ => runUsing c cfg text input host id validate

def Completed (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (reply : Match42.Reply) : Prop :=
  let time := (measureMatch c.matcher cfg text input host).readings.time host.clock
  match reply with
  | .parse e => ∀ id validate, atFront c cfg text input host id validate =
      some (Handoff11.failure (.parse .regex e))
  | .build report => ∃ reason, (∀ id validate, atFront c cfg text input host id validate =
      some (.refusal reason)) ∧
      c.callers.refusals.code.execute reason = some (report, Command42.buildMessage report.code)
  | .worker wire => ∃ n b w a,
      (front c cfg text host).output = .ok (.ready n b) ∧
      ForwardMatch.analyze c.matcher.live.parser.frame.base (ArenaPlan.reserve b.tree)
        time w b.graph input = some a ∧ Match42.finish c.matcher.live cfg b a = .worker wire ∧
      ∀ id validate, atFront c cfg text input host id validate =
        some (.search ⟨.fullMatch,.fullMatch,id,[b.tree.expr],[some b.graph],some input,w⟩)

private theorem front_handoff (c : Certificate pin) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) (r : MatchReadings) {f : Match42.Front}
    (h : (front c cfg text host).output = .ok f) (id : Nat) (validate : Validator) :
    atFront c cfg text input host id validate = some
      (Handoff11.target (services c validate) id (some input)
        (Guarded.prepare cfg (.empty text) (r.time host.clock).measured.buildMs)) := by
  simp only [atFront,h]
  exact runUsing_exact c cfg text input host r id validate

theorem completed (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (width : text.utf8ByteSize < 2^64) {reply : Match42.Reply}
    (done : (measureMatch c.matcher cfg text input host).receipt.output = .ok reply)
    (correct : Match42.Decision cfg text input
      ((measureMatch c.matcher cfg text input host).readings.time host.clock) reply) :
    Completed c cfg text input host reply := by
  let readings := (measureMatch c.matcher cfg text input host).readings
  have opened : ∃ f, (front c cfg text host).output = .ok f := by
    cases h : front c cfg text host with
    | mk paid out =>
      cases out with
      | error fault =>
        have step : Match42.front c.matcher.live (Match42.parserLimits host.limits) host.bytes
            (Match42.policy cfg host.bytes) cfg text = ⟨paid,.error fault⟩ := h
        simp [measureMatch,step,Receipt.tag,Except.mapError] at done
      | ok f => exact ⟨f,rfl⟩
  obtain ⟨f,paid⟩ := opened
  have handoff := front_handoff c cfg text input host readings paid
  cases correct with
  | parse error first =>
    intro id validate
    rw [handoff, (Guarded.refusal_first ..).mpr first]
    rfl
  | build reason first =>
    refine ⟨reason,fun id validate => ?_,?_⟩
    · rw [handoff, (Guarded.refusal_first ..).mpr first]
      rfl
    · rw [c.callers.refusals.correct]
      rcases reason with ⟨label,(size|_),counts⟩
      · cases size <;> rfl
      · rfl
  | worker tree count worker report parsed sized budget deadline sameCap settings total bounded answer =>
    have step : (Match42.front c.matcher.live (Match42.parserLimits host.limits) host.bytes
        (Match42.policy cfg host.bytes) cfg text).output = .ok f := paid
    have afterDone : (matchAfter c.matcher cfg input host f).receipt.output =
        .ok (.worker (some (.ok (.inl report),[.graph,.expression]))) := by
      simpa only [measureMatch,Receipt.tag,step,Except.mapError,Receipt.prepend] using done
    have timing : readings = (matchAfter c.matcher cfg input host f).readings := by
      simp only [readings,measureMatch,Receipt.tag,step,Except.mapError]
    obtain ⟨n,b,w,a,ready,_,left,analyzed,finished⟩ :=
      Command42.matchAfter_worker c.matcher cfg input host f afterDone
    have frontCase := Match42.front_cases c.matcher.live (Match42.parserLimits host.limits) host.bytes
      (Match42.policy cfg host.bytes) cfg text width
    simp only [step,ready] at frontCase
    change Guarded.parse cfg text = .ok b.tree ∧ Size.required b.tree.expr cfg.cap.toNat = .ok n ∧
      Build.run (ArenaPlan.reserve b.tree) b.tree = some b.graph at frontCase
    refine ⟨n,b,w,a,paid.trans (congrArg Except.ok ready),?_,finished,?_⟩
    · change ForwardMatch.analyze c.matcher.live.parser.frame.base (ArenaPlan.reserve b.tree)
        (readings.time host.clock) w b.graph input = some a
      rw [timing]
      exact analyzed
    · intro id validate
      have budgetReady : Guarded.remaining cfg (readings.time host.clock).measured.buildMs = some w := by
        rw [timing]
        exact left
      have prepare : Guarded.prepare cfg (.empty text) (readings.time host.clock).measured.buildMs =
          .ok ⟨.single (.source text b.tree.expr),⟨n,none⟩,w⟩ := by
        simp [Guarded.prepare,Guarded.read,Guarded.sizes,RegexScalarCodec.Operand.ast,
          frontCase.1,frontCase.2.1,budgetReady]
      rw [handoff, prepare]
      simp [Handoff11.target,Handoff11.backend,RegexScalarCodec.QueryInput.operands,
        RegexScalarCodec.Operand.ast,graph c validate frontCase.2.2]

def Denied (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (r : MatchReadings) (cut : Match42.Cut) : Prop :=
  ∀ id validate, atFront c cfg text input host id validate = match cut with
    | .prepare _ => none
    | _ => some (Handoff11.target (services c validate) id (some input)
      (Guarded.prepare cfg (.empty text) (r.time host.clock).measured.buildMs))

theorem denied (c : Certificate pin) (cfg : NativeConfig) (text input : String) (host : MatchHost)
    (r : MatchReadings) {paid cut} (stopped :
      Match42.run c.matcher.live host.limits host.bytes (r.time host.clock) cfg text input =
        ⟨paid,.error (.denied cut)⟩) : Denied c cfg text input host r cut := by
  let time := r.time host.clock
  let deny := Match42.denied cfg host.limits host.bytes
  have out : (Match42.run c.matcher.live host.limits host.bytes time cfg text input).output =
      .error (.denied cut) := congrArg Receipt.output stopped
  change (((front c cfg text host).tag Match42.Cut.prepare).bind fun value =>
    (Match42.after c.matcher.live time cfg input value).run deny).output = _ at out
  cases stage : (front c cfg text host).output with
  | error fault =>
    cases fault with
    | invalidDomain => simp [Receipt.tag,Receipt.bind,stage,Except.mapError,LiveBuild.Fault.map] at out
    | denied op =>
      have which : cut = .prepare op := by
        simpa [Receipt.tag,Receipt.bind,stage,Except.mapError,LiveBuild.Fault.map] using out.symm
      subst cut
      exact fun id validate => by simp [atFront,stage]
  | ok f =>
    have after : ((Match42.after c.matcher.live time cfg input f).run deny).output =
        .error (.denied cut) := by
      simpa [Receipt.tag,Receipt.bind,stage,Except.mapError,Receipt.prepend] using out
    have later : ∃ xs, (Match42.after c.matcher.live time cfg input f).run deny =
        ⟨xs,.error (.denied cut)⟩ := by
      cases h : (Match42.after c.matcher.live time cfg input f).run deny with
      | mk xs result =>
        have same : result = .error (.denied cut) := (congrArg Receipt.output h).symm.trans after
        exact ⟨xs,congrArg (Receipt.mk xs) same⟩
    obtain ⟨xs,halted⟩ := later
    have owners := Match42.after_owners c.matcher.live time cfg input f deny halted
    intro id validate
    cases owners <;> exact front_handoff c cfg text input host r stage id validate

end RegexRel.SourceRelation.Checked.MatchTransfer11
