module

public import RegexRel.SourceRelation.Checked.CommandMatchPhases
public import RegexRel.SourceRelation.Checked.CommandPublish

/-! A single command entry. Header failure stops the command before the
analysis. The typed result records work done even if the final write failed.
Only the delivery projection can be used as a delivered decision. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Options defaultRule defaultSelection)
open ConfigSnapshot (Snapshot)
open BuilderDispatch (Memory)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {pin : Canonical.Capture} {cfg : NativeConfig}

inductive Answer where
  | relation (value : Relation42.Outcome)
  | matchText (value : Match42.Reply)

structure Result where
  delivery : Delivered
  result : Option Answer
  draft : Option Draft

def Result.decision (r : Result) : Option Answer :=
  if r.delivery.complete then r.result else none

def Host.matchHost (h : Host) : MatchHost := ⟨h.clock,h.limits,h.bytes⟩

def analyze (c : Certificate pin) (m : Memory) (host : Host) (cfg : NativeConfig) :
    Request → Option (Answer × Draft)
  | .relation x => do
    let (out,span) ← timedRelation c.relation m cfg x host.clock
    return (.relation out,relationDraft cfg x host.clock span out)
  | .matchText text input => do
    let (reply,draft) ← timedMatch c.matcher cfg text input host.matchHost
    return (.matchText reply,draft)

def interrupted (io : Writes) : Option ByteArray → Bool
  | none => false
  | some bytes => match io.header bytes with
    | .delivered => false
    | .abort .. => true

def startupError (io : Writes) (p : MatchCLI.Process) : Result :=
  ⟨writeBody io p.err false false p.code,none,none⟩

def headerAbort (io : Writes) (header : Option ByteArray) : Result :=
  ⟨deliver io header .empty true false 0,none,none⟩

def finish (io : Writes) (header : Option ByteArray) (json : Bool) (a : Answer)
    (d : Draft) (f : Frame) : Result :=
  ⟨deliver io header f.bytes f.stdout json f.code,some a,some d⟩

def runAt (c : Certificate pin) (m : Memory) (host : Host) (snap : Snapshot)
    (argv : List String) : Option Result := do
  let start ← launch c host.expansion snap argv
  match start with
  | .error p => return startupError host.io p
  | .ok (fields,cfg,h) =>
    let header := if fields.options.printConfig then some h else none
    if interrupted host.io header then return headerAbort host.io header
    let (ans,draft) ← analyze c m host cfg fields.request
    let f ← runFrame c cfg fields.options h draft
    return finish host.io header fields.options.json ans draft f

def run (c : Certificate pin) (m : Memory) (host : Host) (argv : List String) : Option Result :=
  runAt c m host .defaults argv

variable {o : Mode} {x : Request} {host : Host} {m : Memory}
  {snap : Snapshot} {raw : RegexConfig.Config}

theorem interrupted_iff (io : Writes) (header : Option ByteArray) :
    interrupted io header = false ↔ HeaderAccepted io header := by
  cases header with
  | none => simp [interrupted, HeaderAccepted]
  | some bytes => cases h : io.header bytes <;> simp [interrupted, HeaderAccepted, h]

theorem startup_stops (c : Certificate pin) (m : Memory) (host : Host)
    (native : Argv.Native (spell (settings cfg o) x)) {p : MatchCLI.Process}
    (failed : startup snap (settings cfg o).options = some (.error p)) :
    runAt c m host snap (spell (settings cfg o) x) = some (startupError host.io p) ∧
      (startupError host.io p).decision = none ∧
      Published host.io none ⟨p.err,false,p.code⟩ false (startupError host.io p).delivery := by
  refine ⟨?_,by unfold Result.decision; split <;> rfl,published host.io none ⟨p.err,false,p.code⟩ false⟩
  unfold runAt
  rw [launch_spell c host.expansion snap native,failed]
  rfl

private theorem header_eq (cfg : NativeConfig) (o : Mode) (x : Request) :
    (if (fields (settings cfg o) x).options.printConfig then
      some ((headerFor cfg o).getD .empty) else none) = headerFor cfg o := by
  change (if o.printConfig then _ else _) = _
  cases h : o.printConfig <;> simp [headerFor,h]

theorem header_stops (c : Certificate pin) (m : Memory) (read : ConfigSnapshot.Raw snap none raw)
    (scope : CommandScope cfg o x) (stop : interrupted host.io (headerFor cfg o) = true) :
    let r := headerAbort host.io (headerFor cfg o)
    runAt c m host snap (spell (settings cfg o) x) = some r ∧ r.result = none ∧
    r.draft = none ∧ r.decision = none ∧ r.delivery.complete = false ∧
    ∃ b fault n, headerFor cfg o = some b ∧ host.io.header b = .abort fault n ∧
      r.delivery.stdout = b.extract 0 n ∧ r.delivery.stderr = .empty ∧
      r.delivery.stop = .abort fault ∧
      ∀ thread, r.delivery.exit = (InterruptedProcess.observe thread r.delivery.seen).map (·.status) := by
  refine ⟨?_,rfl,rfl,by unfold Result.decision; split <;> rfl,?_⟩
  · simp only [runAt,launch_config c host.expansion read scope,Option.bind_eq_bind,Option.bind,
      header_eq,stop,↓reduceIte]
    rfl
  · cases eq : headerFor cfg o with
    | none => simp [eq,interrupted] at stop
    | some b =>
      cases h : host.io.header b with
      | delivered => simp [eq,interrupted,h] at stop
      | abort fault n =>
        refine ⟨?_,b,fault,n,rfl,h,?_,?_,?_,Delivered.exit_recorded _⟩ <;>
          simp [headerAbort,deliver,h,Delivered.stdout,Delivered.stderr,Delivered.stop]

structure Presented (host : Host) (cfg : NativeConfig) (o : Mode) (r : Result)
    (a : Answer) (d : Draft) : Prop where
  result : r.result = some a
  draft : r.draft = some d
  writes : Published host.io (headerFor cfg o) (frame cfg (settings cfg o).options d) o.json r.delivery
  decision : r.decision = if r.delivery.complete then some a else none

theorem runAt_complete (c : Certificate pin) (read : ConfigSnapshot.Raw snap none raw)
    (scope : CommandScope cfg o x) (accepted : HeaderAccepted host.io (headerFor cfg o))
    {a : Answer} {d : Draft} (computed : analyze c m host cfg x = some (a,d)) :
    ∃ r, runAt c m host snap (spell (settings cfg o) x) = some r ∧
      Presented host cfg o r a d := by
  let f := frame cfg (settings cfg o).options d
  refine ⟨finish host.io (headerFor cfg o) o.json a d f,?_,rfl,rfl,published ..,rfl⟩
  simp only [runAt,launch_config c host.expansion read scope,Option.bind_eq_bind,Option.bind,
    header_eq,(interrupted_iff ..).mpr accepted,Bool.false_eq_true,↓reduceIte]
  have req : (fields (settings cfg o) x).request = x := rfl
  simp only [req,computed,runFrame_exact]
  rfl

private theorem relation_scope {q : RelationModel.Request}
    (scope : CommandScope cfg o (.relation q)) : Scope.Canonical cfg (Guarded.texts q) := by
  cases q <;> exact scope.canonical

variable {q : RelationModel.Request} {text input : String}

theorem relation_at (c : Certificate pin) (read : ConfigSnapshot.Raw snap none raw)
    (scope : CommandScope cfg o (.relation q)) (ascii : cfg.alphabet = .ascii)
    (mem : m.Valid) (clock : host.clock.valid = true)
    (accepted : HeaderAccepted host.io (headerFor cfg o)) :
    ∃ r out span, runAt c m host snap (spell (settings cfg o) (.relation q)) = some r ∧
      Relation42.run c.relation m .command cfg q host.clock = some out ∧
      Relation42.run c.relation m .library cfg q host.clock = some out ∧
      Relation42.Correct c.relation cfg q host.clock out ∧
      MeasuredRelation c.relation cfg q host.clock out span ∧
      Presented host cfg o r (.relation out) (relationDraft cfg q host.clock span out) := by
  obtain ⟨out,span,ran,cmd,lib,correct,time⟩ :=
    timedRelation_complete c.relation (relation_scope scope) ascii mem clock
  have computed : analyze c m host cfg (.relation q) =
      some (.relation out,relationDraft cfg q host.clock span out) := by
    rw [analyze,ran]
    rfl
  obtain ⟨r,ok,bytes⟩ := runAt_complete c read scope accepted computed
  exact ⟨r,out,span,ok,cmd,lib,correct,time,bytes⟩

theorem match_at (c : Certificate pin) (m : Memory) (read : ConfigSnapshot.Raw snap none raw)
    (scope : CommandScope cfg o (.matchText text input))
    (mem : MatchMemory c.matcher cfg text input host.matchHost) (clock : host.clock.valid = true)
    (accepted : HeaderAccepted host.io (headerFor cfg o)) :
    ∃ r reply draft time, runAt c m host snap (spell (settings cfg o) (.matchText text input)) = some r ∧
      (Match42.run c.matcher.live host.limits host.bytes time cfg text input).output = .ok reply ∧
      Match42.Decision cfg text input time reply ∧
      MeasuredMatch c.matcher cfg text input host.matchHost time reply draft ∧
      Presented host cfg o r (.matchText reply) draft := by
  obtain ⟨reply,draft,time,ran,work,decided,measured⟩ :=
    timedMatch_complete c.matcher (text := text) (input := input) scope.canonical clock mem
  have computed : analyze c m host cfg (.matchText text input) =
      some (.matchText reply,draft) := by
    rw [analyze,ran]
    rfl
  obtain ⟨r,ok,bytes⟩ := runAt_complete c read scope accepted computed
  exact ⟨r,reply,draft,time,ok,work,decided,measured,bytes⟩

/-- Ordinary invocations need no precondition on writes, including short returns
or aborts. Use relation_at, match_at and header_stops for --print-config. -/
def ordinary (rule : MatchCLI.Rule) (json stats : Bool) : Mode :=
  {rule,json,stats}

variable {rule : MatchCLI.Rule} {json stats : Bool}

theorem complete (c : Certificate pin)
    (scope : CommandScope cfg (ordinary rule json stats) (.relation q))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    let mode := ordinary rule json stats
    ∃ r out span, run c m host (spell (settings cfg mode) (.relation q)) = some r ∧
      Relation42.run c.relation m .command cfg q host.clock = some out ∧
      Relation42.run c.relation m .library cfg q host.clock = some out ∧
      Relation42.Correct c.relation cfg q host.clock out ∧
      MeasuredRelation c.relation cfg q host.clock out span ∧
      Presented host cfg mode r (.relation out) (relationDraft cfg q host.clock span out) :=
  relation_at c (raw := RegexConfig.defaults) (snap := .defaults) (.inl ⟨rfl,rfl,rfl⟩)
    scope ascii mem clock (by simp [ordinary,headerFor,HeaderAccepted])

theorem match_complete (c : Certificate pin) (m : Memory)
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (mem : MatchMemory c.matcher cfg text input host.matchHost) (clock : host.clock.valid = true) :
    let mode := ordinary rule json stats
    ∃ r reply draft time, run c m host (spell (settings cfg mode) (.matchText text input)) = some r ∧
      (Match42.run c.matcher.live host.limits host.bytes time cfg text input).output = .ok reply ∧
      Match42.Decision cfg text input time reply ∧
      MeasuredMatch c.matcher cfg text input host.matchHost time reply draft ∧
      Presented host cfg mode r (.matchText reply) draft :=
  match_at c m (raw := RegexConfig.defaults) (snap := .defaults) (.inl ⟨rfl,rfl,rfl⟩)
    scope mem clock (by simp [ordinary,headerFor,HeaderAccepted])

/-- The unconditioned Match exit also identifies the first failed allocation.
No successful command process is issued for such a cut. -/
theorem match_cases (c : Certificate pin) (m : Memory)
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (clock : host.clock.valid = true) :
    let o := ordinary rule json stats
    let argv := spell (settings cfg o) (.matchText text input)
    let obs := measureMatch c.matcher cfg text input host.matchHost
    let time := obs.readings.time host.clock
    (∃ paid cut, run c m host argv = none ∧
      Match42.run c.matcher.live host.limits host.bytes time cfg text input = ⟨paid,.error (.denied cut)⟩ ∧
      LiveBuild.FirstDenial (Match42.denied cfg host.limits host.bytes)
        (Match42.reference c.matcher.live host.bytes time cfg text input) paid cut ∧
      Match42.LiveOwners c.matcher.live host.limits host.bytes cfg text paid cut ∧
      Match42.AtCut (Match42.policy cfg host.bytes) text paid cut) ∨
    (∃ r reply draft, run c m host argv = some r ∧
      (Match42.run c.matcher.live host.limits host.bytes time cfg text input).output = .ok reply ∧
      Match42.Decision cfg text input time reply ∧
      MeasuredMatch c.matcher cfg text input host.matchHost time reply draft ∧
      Presented host cfg o r (.matchText reply) draft) := by
  have read : ConfigSnapshot.Raw .defaults none RegexConfig.defaults := .inl ⟨rfl,rfl,rfl⟩
  rcases timedMatch_cases c.matcher (text := text) (input := input) (host := host.matchHost)
      scope.canonical clock with ⟨paid,cut,stop,first,own,atCut,failed⟩ | ⟨reply,draft,ran,work,decided,measured⟩
  · have eq := measureMatch_exact c.matcher cfg text input host.matchHost
    refine .inl ⟨paid,cut,?_,eq.symm.trans stop,first,own,atCut⟩
    have req : (fields (settings cfg (ordinary rule json stats)) (.matchText text input)).request =
        .matchText text input := rfl
    simp only [run,runAt,launch_config c host.expansion read scope,Option.bind_eq_bind,Option.bind,
      header_eq, req,analyze,failed]

    rfl
  · have computed : analyze c m host cfg (.matchText text input) = some (.matchText reply,draft) := by
      rw [analyze,ran]
      rfl
    obtain ⟨r,ok,bytes⟩ := runAt_complete c read scope
      (by simp [ordinary,headerFor,HeaderAccepted]) computed
    exact .inr ⟨r,reply,draft,ok,work,decided,measured,bytes⟩

end RegexRel.SourceRelation.Checked.Command42
