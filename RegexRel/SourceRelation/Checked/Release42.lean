module

public import RegexRel.SourceRelation.Checked.Command42
public import RegexRel.SourceRelation.Checked.CallerEvidence11
public import RegexRel.SourceRelation.Checked.MatchTransfer11
public import RegexRel.SourceMatch.Trust.GuardRefinement10
public import RegexRel.SourceMatch.Trust.OnlineCursorRepeat
public import RegexRel.SourceRelation.Checked.Peak

/-! The five canonical commands use one checked Fix 04 capture. The returned
decision, timings, write receipt, and storage accounting refer to the same
invocation. The executable interpretation uses the external contracts in
the release assumption ledger. -/

@[expose] public section
namespace RegexRel.Release42

open SourceMatch SourceMatch.Trust SourceRelation SourceRelation.Checked
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput)
open BuilderDispatch (Memory)
open Command42 (Certificate Host Mode Result Draft CommandScope Presented ordinary settings spell)

set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

variable {pin : Canonical.Capture} {cfg : NativeConfig} {host : Host} {m : Memory}
  {rule : MatchCLI.Rule} {json stats : Bool}

/-- Every accepted command capture carries the admitted instruction programs
for the Stage 12 character-set and parser decision refinements. These are
local execution theorems. Native-to-model correspondence outside their
proved scope remains the explicit E9 release obligation. -/
def semantic_image (c : Certificate pin) :
    SemanticAdmission12.Image (Artifact.rows pin.mir) := c.semantic

theorem reject_bad_semantics (pin : Canonical.Capture)
    (bad : SemanticAdmission12.admit Fix04.PublicPin.pinBodies = false) :
    Command42.certify pin = none := by
  cases h : Command42.certify pin with
  | none => rfl
  | some c => exact Bool.noConfusion (c.semantic.admitted.symm.trans bad)

/-- Refuse a repinned CLI whose ordinary exit or syntax-help guard is not
the admitted Fix 04 decision graph. -/
theorem reject_bad_exit (pin : Canonical.Capture)
    (bad : CommandExit13.admit Fix04.PublicPin.cliBodies = false) :
    Command42.certify pin = none := by
  cases Command42.certify pin with
  | none => rfl
  | some c => exact Bool.noConfusion (c.exitSemantic.admitted.symm.trans bad)

/-- The match and relation projections use the same checked library
image as the command capture. No separate guard image is supplied. -/
theorem guard_image (c : Certificate pin) :
    ∃ g : GuardProgram (Artifact.rows pin.mir), GuardRefinement10.Verified g := by
  rw [← SidedFrames.common_image (pin := pin) c.matcher.live.parser.frame]
  exact ⟨c.matcher.live.guards, GuardRefinement10.verified _⟩

/-- A completed braced count in the online parser returns the value
of the admitted repeat subgraph, projecting the cursor to UTF-8 bytes. -/
theorem repeat_close (c : Certificate pin) {mir : String} (im : CursorRoute.Image mir)
    (p : RegexSourceLanguage.Policy) (s : ClassRoute.Ready)
    (i j lo : Nat) (hi : Option Nat) (e : RustParserStream.Entry)
    (fits : s.state.input.utf8ByteSize ≤ MatchRelG3CliEndpoint.wordMax)
    (read : RustParserStream.peek s.state.input j = some e) (closing : e.character = '}') :
    RepeatCursor10.execute c.matcher.live.guards.build.bounds.graph p
        (RustParserStream.currentOffset s.state.input i) e.offset lo hi =
      some ((OnlineCursorRepeat.close im p s i j lo hi).map (RepeatCursor10.toByte s.state.input)) := by
  rw [OnlineCursorRepeat.close_exact]
  exact (GuardRefinement10.verified c.matcher.live.guards).nativeBounds p s.state.input i j lo hi e fits read closing

theorem reject_bad_guards (pin : Canonical.Capture)
    (bad : GuardAdmission10.admit Fix04.PublicPin.pinBodies = false) :
    Command42.certify pin = none := by
  unfold Command42.certify
  exact GuardAdmission10.reject _ _ bad

/-- The read equality ties the state counts and the live trace to the request
whose answer was returned. -/
def RelationStorage (c : Certificate pin) (m : Memory) (host : Host) (cfg : NativeConfig)
    (x : RelationModel.Request) (out : Relation42.Outcome) : Prop :=
  ∀ {q : QueryInput}, Guarded.read cfg x = .ok q → Guarded.Admitted cfg q host.clock.buildMillis →
    let bound := Peak.bound NativeStorage.policy (Peak.inputBytes x) (Peak.leftStates q)
      (Peak.rightStates q) cfg.cap.toNat
    bound < 2^63 ∧ ∃ obs : Peak.Live.Observation, obs.query = q ∧ obs.outcome = out ∧
      ∀ caller, Peak.Live.observe c.relation m caller cfg x host.clock = some obs ∧
        Peak.Live.moments c.relation m caller cfg x host.clock ≠ [] ∧
        ∀ moment ∈ Peak.Live.moments c.relation m caller cfg x host.clock, moment.live ≤ bound

structure RelationRun (c : Certificate pin) (m : Memory) (host : Host) (cfg : NativeConfig)
    (mode : Mode) (x : RelationModel.Request) (r : Result) (out : Relation42.Outcome)
    (span : Clock.Span) : Prop where
  run : Command42.run c m host (spell (settings cfg mode) (.relation x)) = some r
  command : Relation42.run c.relation m .command cfg x host.clock = some out
  library : Relation42.run c.relation m .library cfg x host.clock = some out
  correct : Relation42.Correct c.relation cfg x host.clock out
  measured : Command42.MeasuredRelation c.relation cfg x host.clock out span
  presented : Presented host cfg mode r (.relation out) (Command42.relationDraft cfg x host.clock span out)
  storage : RelationStorage c m host cfg x out
  guards : GuardRefinement10.Verified c.relation.frontend.live.guards
  callers : CallerEvidence11.Verified c
  transfer : ∀ id validate, CallerEvidence11.Relation c m cfg x host.clock id validate
  returned : ∀ id validate, CallerEvidence11.RelationReturn c m cfg x host.clock id validate out

private theorem relation (c : Certificate pin) {x : RelationModel.Request}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, RelationRun c m host cfg (ordinary rule json stats) x r out span := by
  obtain ⟨r,out,span,ran,cmd,lib,correct,measured,presented⟩ :=
    Command42.complete c scope ascii mem clock
  have canonical : Scope.Canonical cfg (Guarded.texts x) := by
    cases x <;> exact scope.canonical
  refine ⟨r,out,span,ran,cmd,lib,correct,measured,presented,?_,GuardRefinement10.verified _,
    CallerEvidence11.verified c,CallerEvidence11.relation c mem canonical host.clock,
    CallerEvidence11.relation_return c mem canonical ascii host.clock clock cmd⟩
  intro q read admitted
  obtain ⟨obs,_,_,query,_,_,_,calls⟩ := Peak.execution c.relation canonical ascii mem clock read admitted
  have outcome := Option.some.inj ((calls .command).1.symm.trans cmd)
  exact ⟨Peak.admitted_width canonical admitted,obs,query,outcome,fun caller => (calls caller).2⟩

/-- `empty` shares the checked library outcome, including an earlier guard
refusal, and publishes its measured frame through the write receipt. -/
theorem empty (c : Certificate pin) {text : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.empty text)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, RelationRun c m host cfg (ordinary rule json stats) (.empty text) r out span :=
  relation c scope ascii mem clock

/-- `overlap` uses the product search for a word in both source languages. -/
theorem overlap (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .overlap left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, RelationRun c m host cfg (ordinary rule json stats) (.pair .overlap left right) r out span :=
  relation c scope ascii mem clock

/-- `includes` uses the directional source-language inclusion decision. -/
theorem includes (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .inclusion left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, RelationRun c m host cfg (ordinary rule json stats) (.pair .inclusion left right) r out span :=
  relation c scope ascii mem clock

/-- `equivalent` uses the symmetric source-language equality decision. -/
theorem equivalent (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .equivalence left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, RelationRun c m host cfg (ordinary rule json stats) (.pair .equivalence left right) r out span :=
  relation c scope ascii mem clock

/-- A common allowance of at least `2^63` covers the storage formula.
This includes the ordinary host's allowance of `2^64 - 1`. -/
def UniformMatchMemory (host : Host) : Prop :=
  host.limits = (fun _ => host.bytes) ∧ 2^63 ≤ host.bytes

def MatchStorage (c : Certificate pin) (host : Host) (cfg : NativeConfig) (text input : String)
    (time : Public.Time) : Prop :=
  ∀ {tree : Parsed} {count : Nat}, Guarded.parse cfg text = .ok tree →
    Size.required tree.expr cfg.cap.toNat = .ok count →
    let bytes := text.utf8ByteSize + input.utf8ByteSize
    let bound := Peak.bound NativeStorage.policy bytes count 0 cfg.cap.toNat
    bound < 2^63 ∧
    ∀ cut ∈ Peak.matchVisits (Match42.run c.matcher.live host.limits host.bytes time cfg text input),
      bytes + Peak.matchCutBytes text cut ≤ bound

structure MatchRun (c : Certificate pin) (m : Memory) (host : Host) (cfg : NativeConfig)
    (mode : Mode) (text input : String) (time : Public.Time) (r : Result)
    (reply : Match42.Reply) (draft : Draft) : Prop where
  run : Command42.run c m host (spell (settings cfg mode) (.matchText text input)) = some r
  worker : (Match42.run c.matcher.live host.limits host.bytes time cfg text input).output = .ok reply
  correct : Match42.Decision cfg text input time reply
  measured : Command42.MeasuredMatch c.matcher cfg text input host.matchHost time reply draft
  presented : Presented host cfg mode r (.matchText reply) draft
  storage : MatchStorage c host cfg text input time
  guards : GuardRefinement10.Verified c.matcher.live.guards
  callers : CallerEvidence11.Verified c
  transfer : MatchTransfer11.Completed c cfg text input host.matchHost reply

structure MatchDenied (c : Certificate pin) (m : Memory) (host : Host) (cfg : NativeConfig)
    (mode : Mode) (text input : String) (time : Public.Time)
    (paid : List Match42.Cut) (cut : Match42.Cut) : Prop where
  run : Command42.run c m host (spell (settings cfg mode) (.matchText text input)) = none
  worker : Match42.run c.matcher.live host.limits host.bytes time cfg text input =
    ⟨paid,.error (.denied cut)⟩
  first : LiveBuild.FirstDenial (Match42.denied cfg host.limits host.bytes)
    (Match42.reference c.matcher.live host.bytes time cfg text input) paid cut
  owners : Match42.LiveOwners c.matcher.live host.limits host.bytes cfg text paid cut
  inventory : Match42.AtCut (Match42.policy cfg host.bytes) text paid cut
  storage : MatchStorage c host cfg text input time
  guards : GuardRefinement10.Verified c.matcher.live.guards
  callers : CallerEvidence11.Verified c
  transfer : MatchTransfer11.Denied c cfg text input host.matchHost
    (Command42.measureMatch c.matcher cfg text input host.matchHost).readings cut
  unfunded : ∀ {tree : Parsed} {count : Nat}, Guarded.parse cfg text = .ok tree →
    Size.required tree.expr cfg.cap.toNat = .ok count → ¬ UniformMatchMemory host

variable {text input : String}

/-- Match either offers a measured, semantically certified reply to the
write service or stops at the first denied allocation. A parsed and sized
pattern with the uniform allowance always reaches the reply branch. -/
theorem «match» (c : Certificate pin) (m : Memory)
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (clock : host.clock.valid = true) :
    let mode := ordinary rule json stats
    let obs := Command42.measureMatch c.matcher cfg text input host.matchHost
    let time := obs.readings.time host.clock
    (∃ paid cut, MatchDenied c m host cfg mode text input time paid cut) ∨
    (∃ r reply draft, MatchRun c m host cfg mode text input time r reply draft) := by
  let obs := Command42.measureMatch c.matcher cfg text input host.matchHost
  let time := obs.readings.time host.clock
  have valid := obs.readings.valid host.clock clock input.length
  have storage : MatchStorage c host cfg text input time := by
    intro tree count parsed sized
    exact (Peak.match_complete c.matcher.live host.limits host.bytes scope.canonical valid parsed sized).symm
  rcases Command42.match_cases c m scope clock with ⟨paid,cut,ran,worker,first,owners,inventory⟩ |
    ⟨r,reply,draft,ran,worker,correct,measured,presented⟩
  · refine .inl ⟨paid,cut,ran,worker,first,owners,inventory,storage,GuardRefinement10.verified _,
      CallerEvidence11.verified c,MatchTransfer11.denied c cfg text input host.matchHost obs.readings worker,?_⟩
    intro tree count parsed sized funded
    have room : Peak.matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat ≤ host.bytes :=
      ((le_max_right _ _).trans (Nat.le_add_left _ _)).trans
        ((storage parsed sized).1.le.trans funded.2)
    have granted := Peak.match_funded c.matcher.live time scope.canonical parsed sized room
    obtain ⟨tail,split⟩ := first.1
    have visited : cut ∈ Match42.reference c.matcher.live host.bytes time cfg text input := by
      rw [split]
      exact List.mem_append_right _ List.mem_cons_self
    have denied := first.2.2
    rw [funded.1] at denied
    exact Bool.noConfusion ((granted cut visited).symm.trans denied)
  · have width : text.utf8ByteSize < 2^64 :=
      Nat.lt_of_le_of_lt (scope.canonical.bytes text (by change text ∈ [text,input]; exact List.mem_cons_self)) (by decide)
    have same := Command42.measureMatch_exact c.matcher cfg text input host.matchHost
    have done : obs.receipt.output = .ok reply := by
      change obs.receipt = Match42.run c.matcher.live host.limits host.bytes time cfg text input at same
      rw [same]
      exact worker
    exact .inr ⟨r,reply,draft,ran,worker,correct,measured,presented,storage,GuardRefinement10.verified _,
      CallerEvidence11.verified c,MatchTransfer11.completed c cfg text input host.matchHost width done correct⟩

theorem match_funded (c : Certificate pin) (m : Memory)
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (clock : host.clock.valid = true) (mem : UniformMatchMemory host)
    {tree : Parsed} {count : Nat} (parsed : Guarded.parse cfg text = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok count) :
    let obs := Command42.measureMatch c.matcher cfg text input host.matchHost
    let time := obs.readings.time host.clock
    ∃ r reply draft, MatchRun c m host cfg (ordinary rule json stats) text input time r reply draft := by
  rcases «match» c m scope clock with ⟨_,_,denied⟩ | ran
  · exact (denied.unfunded parsed sized mem).elim
  · exact ran

end RegexRel.Release42
