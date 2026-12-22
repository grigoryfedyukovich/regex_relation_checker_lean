module

public import RegexRel.SourceRelation.Checked.ConfigSnapshot
public import RegexRel.SourceRelation.Checked.CommandWitness
public import RegexRel.SourceRelation.Checked.AuxiliarySink

/-! Dispatch from a file observation. The argv used to select the config
file is the result of benchmark replacement, before flag normalization.
No precomputed projection of the TOML entries is an input. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FileCommand

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DiagnosticRoute (BinaryReads selection)
open ConfigSnapshot (Snapshot allowed display Raw)
open CommandDispatch (Result service)
open CommandBudget (fits resize quote)
open AuxiliarySink (Hook)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open InterruptedProcess (Native)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def preflight (x : Snapshot) : Except String (List String) → Bool
  | .error _ => decide (x = .defaults)
  | .ok v => (StartupVectors.recognize v).any fun parsed => allowed x parsed.options.explicit

theorem before_config (x : Snapshot) (msg : String) :
    preflight x (.error msg) = true ↔ x = .defaults := by simp [preflight]

theorem selected_iff (x : Snapshot) (v : List String) :
    preflight x (.ok v) = true ↔
    ∃ parsed, StartupVectors.recognize v = some parsed ∧ allowed x parsed.options.explicit = true := by
  cases h : StartupVectors.recognize v <;> simp [preflight,h]

theorem selected_path {x : Snapshot} {v ordinary : List String} {fields}
    (checked : preflight x (.ok v) = true)
    (normalized : CommandStart.normalize v = some ordinary)
    (read : Flags.recognize ordinary = some fields) :
    allowed x fields.options.explicit = true := by
  obtain ⟨p,parsed,allow⟩ := (selected_iff ..).mp checked
  obtain ⟨q,r,found,_,_,typed⟩ := (CommandStart.normalize_iff ..).mp normalized
  obtain rfl := Option.some.inj (parsed.symm.trans found)
  obtain rfl := Option.some.inj (read.symm.trans typed)
  exact allow

def observe (hook : Hook) (thread : Nat) : Result Unit → Option Native
  | .main s ans => CommandTranscript.observe ans thread s
  | .auxiliary e => AuxiliarySink.reads e.calls >>= fun ws =>
      AuxiliarySink.nativeOf hook thread ws e.seen

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {clap : StartupVectors.Clap} {probe : String → Bool}
  {files : BinaryReads J} {args : List String} {io : Emit.Service}
  {raw : List ClockSites.Reading} {wire : Option ByteArray}
  {target : String} {a : Limit} {lim : Schema.Limits} {ans : Pair}
  {thread : Nat} {native : Native} {x : Snapshot} {hook : Hook}
  {obs : Delivery.Seen} {answer : CommandReceipt.Answer} {r : Result Unit}

def check (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (target : String) (a : Limit) (lim : Schema.Limits) (clap : StartupVectors.Clap)
    (probe : String → Bool) (files : BinaryReads J) (args : List String) (x : Snapshot)
    (io : Emit.Service) (raw : List ClockSites.Reading) (wire : Option ByteArray)
    (hook : Hook) (thread : Nat) (native : Native) : Option (Result Unit) := do
  guard (preflight x (selection program.base.base.route.original probe files args))
  let r ← CommandDispatch.run program help target a lim clap probe files args x.files display io raw wire
  guard (observe hook thread r = some native)
  return r

theorem check_iff (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    check program help target a lim clap probe files args x io raw wire hook thread native = some r ↔
    preflight x (selection program.base.base.route.original probe files args) = true ∧
    CommandDispatch.run program help target a lim clap probe files args x.files display io raw wire =
      some r ∧ observe hook thread r = some native := by
  unfold check
  by_cases h : preflight x (selection program.base.base.route.original probe files args) = true
  · simp only [guard,h,↓reduceIte,Bind.bind,pure,Option.bind_some,true_and]
    cases CommandDispatch.run program help target a lim clap probe files args x.files display io raw wire with
    | none => simp
    | some result =>
      by_cases ok : observe hook thread result = some native
      · simp [ok]; exact fun e => e ▸ ok
      · simp [ok]; exact fun e => e ▸ ok
  · simp [guard,h]

theorem unique (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) {r' : Result Unit} {other : Native}
    (left : check program help target a lim clap probe files args x io raw wire hook thread native = some r)
    (right : check program help target a lim clap probe files args x io raw wire hook thread other = some r') :
    r = r' ∧ native = other := by
  obtain ⟨_,ran,one⟩ := (check_iff program help).mp left
  obtain ⟨_,also,two⟩ := (check_iff program help).mp right
  obtain rfl := Option.some.inj (ran.symm.trans also)
  exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩

theorem main_iff (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    check program help target a lim clap probe files args x io raw wire hook thread native =
        some (.main obs answer) ↔
    preflight x (selection program.base.base.route.original probe files args) = true ∧
    CommandDispatch.validate program help target a lim clap probe files args x.files display
      io raw wire thread native = some (.main obs answer) := by
  rw [check_iff,CommandDispatch.validate_iff]
  rfl

theorem auxiliary_iff (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) {e} :
    check program help target a lim clap probe files args x io raw wire hook thread native =
        some (.auxiliary e) ↔
    preflight x (selection program.base.base.route.original probe files args) = true ∧
    AuxiliarySink.accepts help pg.guarded.image.delivery pg.guarded.image.entry target
      clap probe files x.files display args io raw wire hook thread e native = true := by
  rw [check_iff,AuxiliarySink.dispatch_iff program help a lim]
  rfl

theorem stopped (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) {why}
    (ok : check program help target a lim clap probe files args x io raw wire hook thread native =
      some (.main obs (.stopped why))) :
    raw = [] ∧ wire = none ∧
    CommandStart.run program.base.base.route (service probe clap) files args
      x.files.service (x.files.format display) io = some (.stop why obs) := by
  have run := ((check_iff program help).mp ok).2.1
  exact ((CommandReceipt.stop_iff program).mp ((CommandDispatch.main_iff program help).mp run)).2

def Started (pr : IntegratedRoute.Program pg) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) (x : Snapshot) : Prop :=
  ∃ v ordinary fields c effective header, selection pr.original probe files args = .ok v ∧
    Argv.Native v ∧ CommandStart.normalize v = some ordinary ∧
    Flags.recognize ordinary = some fields ∧
    Raw x fields.options.explicit c ∧ effective = Config.writes fields.options.flags c ∧
    RegexConfig.ValidConfig effective ∧
    MatchRelG3Config.executableDisplay fields.options.printConfig effective = .ok header

theorem startup (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (ok : check program help target a lim clap probe files args x io raw wire hook thread native =
      some (.main obs (.report ans))) :
    Started program.base.base.route probe files args x := by
  obtain ⟨gate,run,_⟩ := (check_iff program help).mp ok
  obtain ⟨_,ordinary,_,_,reached,_⟩ :=
    (CommandReceipt.report_iff program).mp ((CommandDispatch.main_iff program help).mp run)
  obtain ⟨_,v,fields,cfg,h,pick,bounded,norm,read,_,started,_⟩ :=
    (CommandStart.proceed_iff program.base.base.route).mp reached
  change selection _ probe files args = .ok v at pick
  rw [pick] at gate
  have good := selected_path gate norm read
  obtain ⟨resolved,rendered⟩ := (Config.startup_ok ..).mp started
  obtain ⟨c,source,eq,valid⟩ :=
    (ConfigSnapshot.resolve_iff (Startup.configInput fields.options) x cfg.values).mp ⟨good,resolved⟩
  exact ⟨v,ordinary,fields,c,cfg.values,h,pick,bounded,norm,read,source,eq,valid,rendered⟩

/-- A single snapshot fixes the raw settings, effective stores, timing
trace, original-language findings, predecessor bytes and both thresholds.
Changing the budget cannot introduce a different route or an early exit. -/
theorem report (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (ok : check program help target a lim clap probe files args x io raw wire hook thread native =
      some (.main obs (.report ans))) :
    Started program.base.base.route probe files args x ∧ ClockSites.Backed [] raw ∧
    ∃ file l p s req, wire = some file ∧ PinTransport.replay pg lim l p raw file = some s ∧
      ReportLanguages.Returned program.base lim ans l p s ∧
      raw = ClockSites.readings s.timed.trace ∧ s.timed.trace.valid = true ∧
      MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      CommandWitness.Exact program.base.base.path s ∧
      quote program target a (service probe clap) files args x.files.service
        (x.files.format display) io = some req ∧ fits req req.heap req.stack = true ∧
      ∀ heap stack, check program help target (resize a heap stack) lim clap probe files args
        x io raw wire hook thread native =
        if fits req heap stack then some (.main obs (.report ans)) else none := by
  obtain ⟨gate,accepted⟩ := (main_iff program help).mp ok
  obtain ⟨clock,file,l,p,s,req,same,replayed,lang,read,valid,fit,polls,exactBytes,plan,paid,all⟩ :=
    CommandWitness.checked_report program help accepted
  refine ⟨startup program help ok,clock,file,l,p,s,req,same,replayed,lang,read,valid,fit,polls,
    exactBytes,plan,paid,fun heap stack => ?_⟩
  cases bound : fits req heap stack with
  | true =>
    simp only [↓reduceIte]
    apply (main_iff program help).mpr
    exact ⟨gate,by simp [all,bound]⟩
  | false =>
    have no := all heap stack
    simp only [bound,Bool.false_eq_true,↓reduceIte] at no
    simp only [Bool.false_eq_true,↓reduceIte]
    cases h : check program help target (resize a heap stack) lim clap probe files args
        x io raw wire hook thread native with
    | none => rfl
    | some value =>
      cases value with
      | main seen out =>
        have admission := ((main_iff program help).mp h).2
        rw [no] at admission
        contradiction
      | auxiliary e =>
        obtain ⟨_,absent,_⟩ := (CommandDispatch.auxiliary_iff program help).mp
          ((check_iff program help).mp h).2.1
        rw [same] at absent
        contradiction

end RegexRel.SourceRelation.Checked.FileCommand
