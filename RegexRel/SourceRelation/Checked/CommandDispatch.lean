module

public import RegexRel.SourceRelation.Checked.CommandTranscript

/-! Route disjointness. A non-relation command must be established by the
same successful vector selection as the rest of the command. Failed report
evidence cannot fall through to syntax help or commandless startup. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandDispatch

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DiagnosticRoute (BinaryReads)
open StartupVectors (Clap EarlyClaim)
open BudgetedHeaders (Limit)
open MatchRelG3CliEndpoint (Format)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
variable {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray} {claim : Delivery.Seen}
  {target : String} {a : Limit} {lim : Schema.Limits} {answer : CommandReceipt.Answer}

def separate : StartupVectors.Command → Bool
  | .relation _ => false
  | .missing | .syntax => true

theorem separate_iff (cmd : StartupVectors.Command) :
    separate cmd = true ↔ cmd = .missing ∨ cmd = .syntax := by
  cases cmd <;> simp [separate]

theorem excludes (pr : IntegratedRoute.Program pg) {v : List String} {p : StartupVectors.Parsed}
    (selected : DiagnosticRoute.selection pr.original svc.isFile files args = .ok v)
    (parsed : StartupVectors.recognize v = some p) (aux : separate p.command = true) :
    CommandStart.run pr svc files args fs fmt io = none := by
  cases h : CommandStart.run pr svc files args fs fmt io with
  | none => rfl
  | some next =>
    obtain ⟨_,(⟨_,failed,_⟩ | ⟨vector,picked,ok⟩)⟩ := (CommandStart.run_iff pr).mp h
    · rw [selected] at failed
      contradiction
    have eq := Except.ok.inj (selected.symm.trans picked)
    subst vector
    obtain ⟨_,_,_,norm,_⟩ := (CommandStart.selected_iff _).mp ok
    obtain ⟨p',_,read,cmd,_⟩ := (CommandStart.normalize_iff _ _).mp norm
    obtain rfl := Option.some.inj (parsed.symm.trans read)
    simp [cmd,separate] at aux

theorem no_recovery (program : CharsetRelation.Program pg)
    (blocked : CommandStart.run program.base.base.route svc files args fs fmt io = none) :
    CommandTranscript.recover program target a lim svc files args fs fmt io raw opt = none := by
  unfold CommandTranscript.recover
  cases ht : NativeTarget.admitted target <;> simp [guard,blocked]

inductive Result (I : Type) where
  | main (seen : Delivery.Seen) (answer : CommandReceipt.Answer)
  | auxiliary (early : EarlyClaim I)

def service (probe : String → Bool) (clap : Clap) : Startup.Services :=
  ⟨probe,clap.relation⟩

variable {clap : Clap} {probe : String → Bool} {config : ConfigReceipt.Files I S}
  {display : MatchRelG3ConfigFile.ParseFailure S → String} {e : EarlyClaim I}

def run (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (target : String) (a : Limit) (lim : Schema.Limits) (clap : Clap)
    (probe : String → Bool) (files : BinaryReads J) (args : List String)
    (config : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (io : Emit.Service) (raw : List ClockSites.Reading) (opt : Option ByteArray) :
    Option (Result I) :=
  match CommandTranscript.recover program target a lim (service probe clap) files args
      config.service (config.format display) io raw opt with
  | some (seen,ans) => some (.main seen ans)
  | none => do
    guard (NativeTarget.admitted target)
    guard (opt = none)
    let e ← StartupVectors.observeEarly help pg.guarded.image.delivery pg.guarded.image.entry.stores
      clap probe files config display args io raw
    guard (separate e.startup.parsed.command)
    return .auxiliary e

theorem main_iff (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    run program help target a lim clap probe files args config display io raw opt =
        some (.main claim answer) ↔
    CommandReceipt.check program target a lim (service probe clap) files args
      config.service (config.format display) io raw opt claim = some answer := by
  rw [← CommandTranscript.recover_iff program]
  unfold run
  cases CommandTranscript.recover program target a lim (service probe clap) files args
      config.service (config.format display) io raw opt with
  | none => simp [Option.bind_eq_some_iff]
  | some r => cases r; simp

theorem disjoint [DecidableEq I] (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (observed : StartupVectors.observeEarly help pg.guarded.image.delivery
      pg.guarded.image.entry.stores clap probe files config display args io raw = some e)
    (other : separate e.startup.parsed.command = true) :
    ∀ target a lim raw' opt, CommandTranscript.recover program target a lim
      (service probe clap) files args config.service (config.format display) io raw' opt = none := by
  have valid : StartupVectors.checkEarly help pg.guarded.image.delivery pg.guarded.image.entry.stores
      clap probe files config display args io raw e = true := decide_eq_true observed
  obtain ⟨_,_,started,_⟩ := (StartupVectors.early_exact ..).mp valid
  obtain ⟨_,_,origin,parsed,_,_⟩ := StartupVectors.bound_exact _ _ _ _ _ _ started
  have chosen := StartupVectors.chosen _ _ _ _ _ origin
  have selected : DiagnosticRoute.selection program.base.base.route.original probe files args =
      .ok e.startup.origin.argv := by
    unfold DiagnosticRoute.selection DiagnosticRoute.expand at *
    rw [FailureRoute.paired_expansion program.base.base.route.original help.startup.benchmark]
    exact chosen
  intro target a lim raw' opt
  apply no_recovery
  exact excludes program.base.base.route (svc := service probe clap) selected parsed other

theorem auxiliary_iff [DecidableEq I] (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    run program help target a lim clap probe files args config display io raw opt = some (.auxiliary e) ↔
    NativeTarget.admitted target = true ∧ opt = none ∧
      StartupVectors.observeEarly help pg.guarded.image.delivery pg.guarded.image.entry.stores
        clap probe files config display args io raw = some e ∧ separate e.startup.parsed.command = true := by
  unfold run
  constructor
  · intro h
    cases r : CommandTranscript.recover program target a lim (service probe clap) files args
        config.service (config.format display) io raw opt with
    | some pair => cases pair; simp [r] at h
    | none =>
      by_cases t : NativeTarget.admitted target = true
      · by_cases absent : opt = none
        · rw [r] at h
          simp only [t,absent,guard,↓reduceIte,pure,Bind.bind,Option.bind_some] at h
          obtain ⟨x,ran,out⟩ := Option.bind_eq_some_iff.mp h
          cases sep : separate x.startup.parsed.command <;> simp [sep] at out
          subst x
          exact ⟨t,absent,ran,sep⟩
        · simp [r,guard,t,absent] at h
      · simp [r,guard,t] at h
  · rintro ⟨t,absent,ran,sep⟩
    rw [disjoint program help ran sep]
    simp [guard,t,absent,ran,sep]

theorem auxiliary_both [DecidableEq I] (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (patched : SyntaxStartup.Program pg.guarded.candidate.cli pin.mir)
    (ok : run program help target a lim clap probe files args config display io raw opt =
      some (.auxiliary e)) :
    raw = [] ∧ opt = none ∧ e.evidence = none ∧
      (e.startup.parsed.command = .missing ∨ e.startup.parsed.command = .syntax) ∧
      StartupVectors.observeEarly patched pg.guarded.image.delivery pg.guarded.image.entry.stores
        clap probe files config display args io raw = some e ∧
      ∃ script, StartupVectors.earlyScript help pg.guarded.image.delivery pg.guarded.image.entry.stores
          e.startup.parsed config display io = some script ∧
        e = StartupVectors.earlyClaim e.startup (Emit.play io script) := by
  obtain ⟨_,absent,ran,sep⟩ := (auxiliary_iff program help).mp ok
  have valid : StartupVectors.checkEarly help pg.guarded.image.delivery pg.guarded.image.entry.stores
      clap probe files config display args io raw e = true := decide_eq_true ran
  obtain ⟨empty,none,_,script⟩ := (StartupVectors.early_exact ..).mp valid
  exact ⟨empty,absent,none,(separate_iff _).mp sep,
    (StartupVectors.paired_early help patched ..).symm.trans ran,script⟩

/-- The auxiliary profile accepts a normal process exit. We have no auxiliary
panic-hook contract here. A relation transcript uses its site-specific profile. -/
def nativeOf (thread : Nat) : Result I → Option InterruptedProcess.Native
  | .main seen out => CommandTranscript.observe out thread seen
  | .auxiliary ev => match ev.seen.stop with
    | .exit status => some ⟨status.toNat,ev.seen.out,ev.seen.err⟩
    | .abort _ | .unavailable => none

def validate (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (target : String) (a : Limit) (lim : Schema.Limits) (clap : Clap)
    (probe : String → Bool) (files : BinaryReads J) (args : List String)
    (config : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (io : Emit.Service) (raw : List ClockSites.Reading) (opt : Option ByteArray)
    (thread : Nat) (native : InterruptedProcess.Native) : Option (Result I) := do
  let r ← run program help target a lim clap probe files args config display io raw opt
  guard (nativeOf thread r = some native)
  return r

variable {native : InterruptedProcess.Native} {thread : Nat} {result : Result I}

theorem validate_iff (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    validate program help target a lim clap probe files args config display io raw opt thread native =
        some result ↔
    run program help target a lim clap probe files args config display io raw opt = some result ∧
      nativeOf thread result = some native := by
  unfold validate
  cases r : run program help target a lim clap probe files args config display io raw opt with
  | none => simp
  | some actual =>
    by_cases h : nativeOf thread actual = some native
    · simp [guard,h]
      exact fun eq => eq ▸ h
    · simp [guard,h]
      exact fun eq => eq ▸ h

theorem main_native (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir) :
    (∃ seen, validate program help target a lim clap probe files args config display io raw opt
        thread native = some (.main seen answer)) ↔
    CommandTranscript.verify program target a lim (service probe clap) files args config.service
      (config.format display) io raw opt thread native = some answer := by
  simp only [validate_iff,main_iff,nativeOf,CommandTranscript.verify_iff]

theorem auxiliary_native [DecidableEq I] (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (patched : SyntaxStartup.Program pg.guarded.candidate.cli pin.mir)
    (ok : validate program help target a lim clap probe files args config display io raw opt
      thread native = some (.auxiliary e)) :
    raw = [] ∧ opt = none ∧ e.evidence = none ∧
      (e.startup.parsed.command = .missing ∨ e.startup.parsed.command = .syntax) ∧
      StartupVectors.observeEarly patched pg.guarded.image.delivery pg.guarded.image.entry.stores
        clap probe files config display args io raw = some e ∧
      ∃ status, e.seen.stop = .exit status ∧ native = ⟨status.toNat,e.seen.out,e.seen.err⟩ := by
  obtain ⟨ran,obs⟩ := (validate_iff program help).mp ok
  obtain ⟨empty,absent,noEvidence,other,same,_⟩ := auxiliary_both program help patched ran
  refine ⟨empty,absent,noEvidence,other,same,?_⟩
  cases h : e.seen.stop with
  | abort _ | unavailable => simp [nativeOf,h] at obs
  | exit s =>
    simp only [nativeOf,h,Option.some.injEq] at obs
    exact ⟨s,rfl,obs.symm⟩

theorem unique_native (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    {second : InterruptedProcess.Native} {other : Result I}
    (first : validate program help target a lim clap probe files args config display io raw opt
      thread native = some result)
    (next : validate program help target a lim clap probe files args config display io raw opt
      thread second = some other) :
    result = other ∧ native = second := by
  obtain ⟨h,left⟩ := (validate_iff program help).mp first
  obtain ⟨k,right⟩ := (validate_iff program help).mp next
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact ⟨rfl,Option.some.inj (left.symm.trans right)⟩

end RegexRel.SourceRelation.Checked.CommandDispatch
