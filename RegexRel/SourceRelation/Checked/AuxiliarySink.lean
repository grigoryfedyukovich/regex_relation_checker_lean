module

public import RegexRel.SourceRelation.Checked.CommandDispatch

/-! Auxiliary native transcripts retain the exact write attempts from the
selected command. The Linux adapter uses the faulting write's channel to
choose the external panic-hook profile. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AuxiliarySink

open SourceMatch SourceMatch.Trust
open SourceMatch.Emit
open StartupVectors (Parsed EarlyClaim)
open InterruptedProcess (Native)
open MatchRelG3RawNfa (NativeConfig)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

structure Write where
  site : Site
  frame : ByteArray
  receipt : Receipt
  deriving DecidableEq

def Write.event (w : Write) : Emit.Event := (.write w.site w.frame,w.receipt)

def Write.call (w : Write) : StartupEvidence.Action × Receipt :=
  (.write w.site w.frame,w.receipt)

def Write.prefix (w : Write) : ByteArray := w.receipt.bytes w.frame

theorem Write.prefix_exact (w : Write) :
    w.prefix.size = Delivery.count w.frame.size w.receipt ∧
    w.prefix = w.frame.extract 0 (Delivery.count w.frame.size w.receipt) :=
  Delivery.count_exact w.frame w.receipt

def reads : List (StartupEvidence.Action × Receipt) → Option (List Write)
  | [] => some []
  | (.write site frame, receipt) :: tail =>
    (reads tail).map (⟨site,frame,receipt⟩ :: ·)
  | _ => none

theorem reads_written (ws : List Write) : reads (ws.map Write.call) = some ws := by
  induction ws with
  | nil => rfl
  | cons w tail ih => simp [reads,List.map,Write.call,ih]

/-- The auxiliary routes attempt either one write, or a configuration
header followed by the Syntax frame when that header call returns. -/
inductive Plan where
  | one (site : Site) (frame : ByteArray) (code : UInt8)
  | syntaxWithHeader (header frame : ByteArray)

def Plan.script : Plan → Script
  | .one site frame code => .step (.write site frame) (fun _ => .exit code)
  | .syntaxWithHeader header frame =>
    .step (.write .header header) (fun _ => SyntaxStartup.write frame)

def Plan.writes (io : Emit.Service) : Plan → List Write
  | .one site frame _ => [⟨site,frame,io site frame⟩]
  | .syntaxWithHeader header frame =>
    let first : Write := ⟨.header,header,io .header header⟩
    first :: if first.receipt.fault.isSome then [] else [⟨.text,frame,io .text frame⟩]

def Write.stop (w : Write) (otherwise : UInt8) : Emit.Stop :=
  match w.receipt.fault with
  | none => .exit otherwise
  | some f => .abort f

def Plan.stop (io : Emit.Service) : Plan → Emit.Stop
  | .one site frame code => (⟨site,frame,io site frame⟩ : Write).stop code
  | .syntaxWithHeader header frame =>
    match (io .header header).fault with
    | some f => .abort f
    | none => (⟨.text,frame,io .text frame⟩ : Write).stop 0

theorem Plan.play_exact (p : Plan) (io : Emit.Service) :
    play io p.script = ⟨(p.writes io).map Write.event,p.stop io⟩ := by
  cases p with
  | one site frame code =>
    cases h : io site frame <;>
      simp [Plan.script,Plan.writes,Plan.stop,Write.event,Write.stop,play,response,h,Receipt.fault,Trace.push]
  | syntaxWithHeader header frame =>
    cases h : io .header header <;> cases k : io .text frame <;>
      simp [Plan.script,Plan.writes,Plan.stop,Write.event,Write.stop,SyntaxStartup.write,
        play,response,h,k,Receipt.fault,Trace.push]

/-- Rebuild a service on the attempted site/frame pairs in a write receipt.
Only the ordered calls consumed by the selected script are compared. -/
def recorded (ws : List Write) : Emit.Service := fun site frame =>
  ((ws.find? fun w => decide (w.site = site ∧ w.frame = frame)).map Write.receipt).getD .delivered

theorem Plan.recorded_exact (p : Plan) (io : Emit.Service) :
    play (recorded (p.writes io)) p.script = play io p.script := by
  rw [p.play_exact (recorded (p.writes io)),p.play_exact io]
  cases p with
  | one site frame code =>
    simp [Plan.writes,Plan.stop,recorded]
  | syntaxWithHeader header frame =>
    cases first : io .header header <;>
      simp [Plan.writes,Plan.stop,recorded,first,Receipt.fault]

theorem Plan.header_abort (io : Emit.Service) (header frame : ByteArray) {f : Fault} {n : Nat}
    (h : io .header header = .abort f n) :
    let p := Plan.syntaxWithHeader header frame
    p.writes io = [⟨.header,header,.abort f n⟩] ∧ p.stop io = .abort f ∧
      Delivery.seen (play io p.script) = ⟨.abort f,header.extract 0 n,ByteArray.empty⟩ := by
  simp [Plan.writes,Plan.stop,Plan.script,play,response,h,Receipt.fault,Delivery.seen,
    Emit.stream,Site.channel,Receipt.bytes]

theorem Plan.syntax_abort (io : Emit.Service) (header frame : ByteArray) {f : Fault} {n : Nat}
    (headerOk : (io .header header).fault = none) (h : io .text frame = .abort f n) :
    let p := Plan.syntaxWithHeader header frame
    p.writes io = [⟨.header,header,io .header header⟩,⟨.text,frame,.abort f n⟩] ∧
      p.stop io = .abort f ∧
      Delivery.seen (play io p.script) =
        ⟨.abort f,(io .header header).bytes header ++ frame.extract 0 n,ByteArray.empty⟩ := by
  cases first : io .header header <;>
    simp [Plan.writes,Plan.stop,Write.stop,Plan.script,play,response,first,h,Receipt.fault,
      Delivery.seen,Emit.stream,Site.channel,Receipt.bytes,SyntaxStartup.write,Trace.push] at headerOk ⊢

def plan (p : SyntaxStartup.Program cli lib) (parsed : Parsed)
    (config : Except MatchCLI.Process (NativeConfig × ByteArray)) : Option Plan :=
  match parsed.command with
  | .relation _ => none
  | .missing => some (match config with
    | .error e => .one .diagnostic e.err e.code
    | .ok (_,header) => if parsed.options.printConfig then .one .header header 0
      else .one .diagnostic (DiagnosticRoute.missingMessage ++ "\n").toUTF8 2)
  | .syntax => some (match config with
    | .error e => .one .diagnostic e.err e.code
    | .ok (_,header) => if parsed.options.printConfig then .syntaxWithHeader header p.frame
      else .one .text p.frame 0)

variable {cli lib : String} {entry : Entry.Program}
variable {I S J : Type} {clap : StartupVectors.Clap} {probe : String → Bool}
variable {files : DiagnosticRoute.BinaryReads J} {args : List String}
variable {cfg : ConfigReceipt.Files I S} {display : MatchRelG3ConfigFile.ParseFailure S → String}
variable {io : Emit.Service} {raw : List ClockSites.Reading} {wire : Option ByteArray}
variable {target : String} {e : EarlyClaim I}

theorem plan_link (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program cli)
    (loaded : Entry.decode cli = some entry) (parsed : Parsed)
    (aux : CommandDispatch.separate parsed.command = true) :
    StartupVectors.earlyScript p delivery entry.stores parsed cfg display io =
      (plan p parsed (Config.startup (Startup.configInput parsed.options) cfg.service
        (cfg.format display))).map Plan.script := by
  cases cmd : parsed.command with
  | relation r => simp [CommandDispatch.separate,cmd] at aux
  | missing =>
    simp only [StartupVectors.earlyScript,cmd,DiagnosticRoute.no_command_exact _ _ loaded,plan]
    cases c : Config.startup (Startup.configInput parsed.options) cfg.service (cfg.format display) with
    | error => rfl
    | ok pair =>
      cases pair
      cases parsed.options.printConfig <;> simp [Plan.script,Emit.reject]
  | «syntax» =>
    simp only [StartupVectors.earlyScript,cmd,SyntaxStartup.run_exact _ _ loaded,plan]
    cases c : Config.startup (Startup.configInput parsed.options) cfg.service (cfg.format display) with
    | error => rfl
    | ok pair =>
      cases pair
      cases parsed.options.printConfig <;>
        simp [Delivery.withHeader,delivery.checked,Delivery.canonical,Plan.script,SyntaxStartup.write]

/-- The available profile assumes full delivery of the default hook after
a stdout failure. The unavailable profile assumes that the aborting
stderr sink also prevents the hook's write. The abort adapter is limited
to the two probed Linux errors. -/
inductive Hook where
  | stderrAvailable | stderrUnavailable
  deriving DecidableEq

def nativeOf (hook : Hook) (thread : Nat) (ws : List Write) (seen : Delivery.Seen) : Option Native :=
  match seen.stop with
  | .exit code => some ⟨code.toNat,seen.out,seen.err⟩
  | .abort .panic | .unavailable => none
  | .abort f => do
    let last ← ws.getLast?
    guard (last.receipt.fault = some f)
    if last.site = .diagnostic then
      guard (hook = .stderrUnavailable)
      return ⟨-6,seen.out,seen.err⟩
    else
      guard (hook = .stderrAvailable)
      InterruptedProcess.observe thread seen

theorem native_diagnostic_abort (thread : Nat) (before : List Write)
    (frame out err : ByteArray) (count : Nat) (f : Fault)
    (supported : f = .brokenPipe ∨ f = .otherWrite) :
    nativeOf .stderrUnavailable thread (before ++ [⟨.diagnostic,frame,.abort f count⟩])
      ⟨.abort f,out,err⟩ = some ⟨-6,out,err⟩ := by
  rcases supported with rfl | rfl <;>
    simp [nativeOf,Receipt.fault,guard]

theorem native_stdout_abort (thread : Nat) (before : List Write) (site : Site)
    (frame out err : ByteArray) (count : Nat) (f : Fault) (stdout : site ≠ .diagnostic)
    (supported : f = .brokenPipe ∨ f = .otherWrite) :
    nativeOf .stderrAvailable thread (before ++ [⟨site,frame,.abort f count⟩])
      ⟨.abort f,out,err⟩ = InterruptedProcess.observe thread ⟨.abort f,out,err⟩ := by
  rcases supported with rfl | rfl <;>
    simp [nativeOf,Receipt.fault,guard,stdout]

def accepts [DecidableEq I] (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original)
    (entry : Entry.Program) (target : String) (clap : StartupVectors.Clap) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (cfg : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (args : List String)
    (io : Emit.Service) (raw : List ClockSites.Reading) (wire : Option ByteArray)
    (hook : Hook) (thread : Nat) (reported : EarlyClaim I) (native : Native) : Bool :=
  NativeTarget.admitted target && wire.isNone &&
  CommandDispatch.separate reported.startup.parsed.command &&
  StartupVectors.checkEarly p delivery entry.stores clap probe files cfg display args io raw reported &&
  decide ((reads reported.calls >>= fun ws => nativeOf hook thread ws reported.seen) = some native)

variable {hook : Hook} {thread : Nat} {native : Native}

theorem accepts_iff [DecidableEq I] (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original) :
    accepts p delivery entry target clap probe files cfg display args io raw wire hook thread e native = true ↔
      NativeTarget.admitted target = true ∧ wire = none ∧
      CommandDispatch.separate e.startup.parsed.command = true ∧
      StartupVectors.observeEarly p delivery entry.stores clap probe files cfg display args io raw = some e ∧
      (reads e.calls >>= fun ws => nativeOf hook thread ws e.seen) = some native := by
  simp [accepts,StartupVectors.checkEarly,Bool.and_eq_true, and_assoc]

theorem dispatch_iff {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    [DecidableEq I] (program : CharsetRelation.Program pg)
    (p : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (limit : BudgetedHeaders.Limit) (limits : RelationEvidence.Schema.Limits) :
    accepts p pg.guarded.image.delivery pg.guarded.image.entry target
      clap probe files cfg display args io raw wire hook thread e native = true ↔
      CommandDispatch.run program p target limit limits clap probe files args cfg display io raw wire =
        some (.auxiliary e) ∧
      (reads e.calls >>= fun ws => nativeOf hook thread ws e.seen) = some native := by
  rw [accepts_iff p,CommandDispatch.auxiliary_iff program p]
  exact ⟨fun ⟨t,w,sep,obs,n⟩ => ⟨⟨t,w,obs,sep⟩,n⟩,
    fun ⟨⟨t,w,obs,sep⟩,n⟩ => ⟨t,w,sep,obs,n⟩⟩

theorem launch_exact [DecidableEq I] (p : SyntaxStartup.Program cli lib)
    (q : SyntaxStartup.Program other lib) (delivery : Delivery.Program cli)
    (loaded : Entry.decode cli = some entry)
    (ok : accepts p delivery entry target clap probe files cfg display args io raw wire hook thread e native = true) :
    raw = [] ∧ wire = none ∧ e.evidence = none ∧ Argv.Native args ∧
    Argv.Native e.startup.origin.argv ∧
    DiagnosticRoute.selection p.startup.benchmark probe files args = .ok e.startup.origin.argv ∧
    StartupVectors.recognize e.startup.origin.argv = some e.startup.parsed ∧
    StartupVectors.agrees clap e.startup.origin.argv e.startup.parsed ∧
    ConfigReceipt.origin cfg e.startup.parsed.options.explicit = e.startup.config ∧
    accepts q delivery entry target clap probe files cfg display args io raw wire hook thread e native = true ∧
    ∃ scheduled, plan p e.startup.parsed (Config.startup (Startup.configInput e.startup.parsed.options)
        cfg.service (cfg.format display)) = some scheduled ∧
      StartupVectors.earlyScript p delivery entry.stores e.startup.parsed cfg display io = some scheduled.script ∧
      StartupVectors.earlyScript q delivery entry.stores e.startup.parsed cfg display io = some scheduled.script ∧
      e.calls = (scheduled.writes io).map Write.call ∧
      e.seen = Delivery.seen ⟨(scheduled.writes io).map Write.event,scheduled.stop io⟩ ∧
      nativeOf hook thread (scheduled.writes io) e.seen = some native := by
  obtain ⟨admitted,absent,aux,observed,observedNative⟩ := (accepts_iff p delivery).mp ok
  have early : StartupVectors.checkEarly p delivery entry.stores clap probe files cfg display args io raw e = true :=
    decide_eq_true observed
  obtain ⟨empty,noFile,bound,script,built,created⟩ := (StartupVectors.early_exact ..).mp early
  obtain ⟨valid,selected,choice,parsed,actually,origin⟩ := StartupVectors.bound_exact _ _ _ _ _ _ bound
  have paired := StartupVectors.paired_early p q delivery entry.stores clap probe files cfg display args io raw
  have sameScript := StartupVectors.paired_early_script p q delivery entry.stores e.startup.parsed cfg display io
  refine ⟨empty,absent,noFile,valid,selected,StartupVectors.chosen _ _ _ _ _ choice,parsed,actually,
    origin,(accepts_iff q delivery).mpr ⟨admitted,absent,aux,paired.symm.trans observed,observedNative⟩,?_⟩
  have model := plan_link (cfg := cfg) (display := display) (io := io) p delivery loaded e.startup.parsed aux
  rw [model] at built
  obtain ⟨scheduled,described,eq⟩ := Option.map_eq_some_iff.mp built
  subst script
  have played := scheduled.play_exact io
  have exactCalls : e.calls = (scheduled.writes io).map Write.call := by
    rw [created,played]
    simp [StartupVectors.earlyClaim,List.map_map,Function.comp_def,Write.event,Write.call,StartupEvidence.action]
  refine ⟨scheduled,described,model.trans (by simp [described]),
    sameScript.symm.trans (model.trans (by simp [described])),exactCalls,?_,?_⟩
  · rw [created,played]
    rfl
  · simpa only [exactCalls,reads_written,Bind.bind,Option.bind_some] using observedNative

/-- Replaying the consumed receipt needs only the sampled writes. The
claim check still compares every site, attempted frame and receipt in order. -/
theorem replay_receipts [DecidableEq I] (p : SyntaxStartup.Program cli lib)
    (delivery : Delivery.Program cli) (loaded : Entry.decode cli = some entry)
    (ok : accepts p delivery entry target clap probe files cfg display args io raw wire hook thread e native = true) :
    ∃ ws, reads e.calls = some ws ∧
      accepts p delivery entry target clap probe files cfg display args (recorded ws) raw wire
        hook thread e native = true := by
  obtain ⟨accepted,absent,aux,obs,n⟩ := (accepts_iff p delivery).mp ok
  have early : StartupVectors.checkEarly p delivery entry.stores clap probe files cfg display args io raw e = true :=
    decide_eq_true obs
  obtain ⟨empty,noFile,bound,script,built,created⟩ := (StartupVectors.early_exact ..).mp early
  obtain ⟨_,_,_,_,_,_,_,_,_,_,scheduled,described,scriptEq,_,calls,_,_⟩ :=
    launch_exact p p delivery loaded ok
  have same := Option.some.inj (built.symm.trans scriptEq)
  subst script
  refine ⟨scheduled.writes io,by rw [calls,reads_written],(accepts_iff p delivery).mpr
    ⟨accepted,absent,aux,?_,n⟩⟩
  apply of_decide_eq_true
  apply (StartupVectors.early_exact ..).mpr
  refine ⟨empty,noFile,bound,scheduled.script,?_,?_⟩
  · rw [plan_link p delivery loaded e.startup.parsed aux,described]
    rfl
  · rwa [Plan.recorded_exact]

theorem unique [DecidableEq I] (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program cli)
    {e' : EarlyClaim I} {n' : Native}
    (first : accepts p delivery entry target clap probe files cfg display args io raw wire hook thread e native = true)
    (next : accepts p delivery entry target clap probe files cfg display args io raw wire hook thread e' n' = true) :
    e = e' ∧ native = n' := by
  obtain ⟨_,_,_,before,h⟩ := (accepts_iff p delivery).mp first
  obtain ⟨_,_,_,after,k⟩ := (accepts_iff p delivery).mp next
  have same := Option.some.inj (before.symm.trans after)
  subst e'
  exact ⟨rfl,Option.some.inj (h.symm.trans k)⟩

end RegexRel.SourceRelation.Checked.AuxiliarySink
