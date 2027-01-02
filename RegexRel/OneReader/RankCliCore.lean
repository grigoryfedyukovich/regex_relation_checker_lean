import RegexRel.OneReader.RankCliReply
import RegexRel.OneReader.RankFrontier
import RegexRel.OneReader.RankMatch

/-! Replay the historical callee on the exact frame selected from the
default command-line invocation. The only first-party replay hypotheses
concern reached packets in the computed residual inventory. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedRegistry
open MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 32000
set_option maxHeartbeats 13000000

def frameCall (cfg : Setup) (d : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) : ClosedRegistry.Invocation :=
  let caller := dispatchCaller seed cmd json verbose rule
  let u := registryCommand cmd
  ⟨cfg,d,OrdinarySelection.childSeed caller u,caller 2,u⟩

theorem selected_of_remaining (cfg : Setup) (d : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) (w : World) (plan : OperandPlan)
    (gate : Ranked.gate cfg.img = true) (budgets : cfg.operands = some plan)
    (ref : Ranked.Reference cfg.img (registryCommand cmd).portal.core.relation plan w)
    (tags : (registryCommand cmd).tags w) {child : Store} :
    let initial := frameCall cfg d seed cmd json verbose rule
    let a := initial.withRoom plan.ranks w
    a.reference w = some child → a.remaining w →
    selectedCore (a.rooted w).setup (a.depth+1) seed cmd json verbose rule = some child := by
  intro initial a ran rest
  have complete := a.complete_of_remaining w gate (plan := plan) budgets ref
    (initial.withRoom_enough plan.ranks w) rest
  have core := a.from_success w tags complete ran
  exact selected_core_of_core_run core

/-- These are the caller's three inherited journals, before the Match
entry initializes the worker journal. -/
def matchSeed (caller : Store) :=
  ((caller.set 73 (caller 990)).set 74 (caller 992)).set 95 (caller 991)

def defaults : NativeConfig := {}

theorem packet_defaults : ConfigForm.native.packet defaults = config := by rfl

theorem match_frame (cfg : Setup) (d : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) :
    let caller := dispatchCaller seed (.membership p x) json verbose rule
    frameCall cfg d seed (.membership p x) json verbose rule =
    ClosedRegistry.Invocation.membership cfg d (matchSeed caller) p x
      (ConfigForm.native.packet defaults) := by
  rw [packet_defaults]
  rfl

/-- The returned value and the four journals observed by the runner. -/
def matchReply (cfg : Setup) (depth : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) (obs : MatchCheckedEntry.Observation) : Prop :=
  let cmd := Dispatch.Command.membership p x
  let caller := dispatchCaller seed cmd json verbose rule
  ∃ child after,
    selectedCore cfg depth seed cmd json verbose rule = some child ∧
    analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd) caller =
      some (obs.result,after) ∧
    MatchCheckedEntry.observe child = obs ∧
    after 990 = obs.callerDrops ∧ after 991 = obs.validationDrops ∧
    after 992 = obs.reportDrops ∧ after 993 = obs.worker

theorem reply_of_selection {cfg : Setup} {depth : Nat} {seed : Store} {p x : String}
    {json verbose : Bool} {rule : Val} {child : Store}
    (typed : Portal.membership.checked cfg.img = true)
    (selected : selectedCore cfg depth seed (.membership p x) json verbose rule = some child) :
    matchReply cfg depth seed p x json verbose rule (MatchCheckedEntry.observe child) := by
  have reply := analysis_of_selected_core (cfg := cfg) (cmd := .membership p x) (Bool.and_eq_true_iff.mp typed).2 selected
  exact ⟨child,_,selected,reply,rfl,rfl,rfl,rfl,rfl⟩

/-- The canonical source theorem supplies the historical success on the
actual CLI frame, for every amount of extra core fuel. No successful
run of the installed service or access to an arbitrary reply is assumed. -/
theorem canonical_match_reply {img : Array String} (pin cli candidate : Array String)
    (ready : Ranked.ready img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical defaults texts)
    (p x : String) (member : p ∈ texts) (subjectMember : x ∈ texts)
    (seed : Store) (json verbose : Bool) (rule : Val) (time : SourceMatch.Public.Time)
    (extra : Nat) (width : ∀ i, time.measured.parsingMs + time.measured.buildMs +
      clock time.worker i + time.measured.validationMs < 2^128) :
    let cmd := Dispatch.Command.membership p x
    let s := matchSeed (dispatchCaller seed cmd json verbose rule)
    ∃ budget fuel obs,
      PublicVMSpec img time.worker defaults (nativeRuntime defaults) nativeOpaque time.measured.parsingMs
        time.measured.buildMs time.measured.validationMs s p x obs ∧
      ValueMatchDecision defaults p x time obs ∧
      ∀ (k d : Nat) (services : ClosedRegistry.Services),
        let plan := matchPlan defaults .native budget
        let cfg : Setup := ⟨pin,img,fuel+k,services,some plan⟩
        let w := matchReference img defaults .native time budget
        let a := (frameCall cfg d seed cmd json verbose rule).withRoom plan.ranks w
        a.accept cli candidate = true ∧
        (a.remaining w → matchReply (a.rooted w).setup (a.depth+1) seed p x json verbose rule obs) := by
  intro cmd s
  obtain ⟨budget,fuel,obs,spec,ran⟩ := nativeStrictCanonicalMatch gate texts scope p x
    member subjectMember .native s time.worker extra time.measured.parsingMs time.measured.buildMs
    time.measured.validationMs width
  have full := fullMatchGates_of_check (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  refine ⟨budget,fuel,obs,spec,publicVM_oldAnswer time scope.cap.2 width spec,?_⟩
  intro k d services plan cfg w a
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,typed⟩,?_⟩
  intro remaining
  have success := ran k
  unfold runNativeStrictPlan at success
  rw [gate] at success
  change MatchCheckedEntry.runPublic img w s (.str p) (.str x)
    (ConfigForm.native.packet defaults) (fuel+k) = some obs at success
  rw [MatchCheckedEntry.runPublic_exact full.caller full.promoted] at success
  have recorded : (a.reference w).map MatchCheckedEntry.observe = some obs := by
    unfold a
    rw [match_frame]
    exact success
  obtain ⟨child,run,returned⟩ := Option.map_eq_some_iff.mp recorded
  have selected := selected_of_remaining cfg d seed cmd json verbose rule w plan
    (Bool.and_eq_true_iff.mp ready).1 rfl (match_ranked img defaults .native time budget ready)
    trivial run remaining
  rw [← returned]
  exact reply_of_selection typed selected

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
