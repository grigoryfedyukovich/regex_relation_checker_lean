module

public import RegexRel.SourceRelation.Checked.IntegratedRoute

/-! A successful benchmark expansion feeds the expanded vector straight
to command parsing. A filesystem probe belongs to the original final
argument. The restricted ordinary argument reader is reused as a
projection of Clap on the expanded vector with its probe disabled.
Continuation evidence retains its original command, configuration and
clock bindings. The theorem uses Clap agreement on the selected vector. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PublicationRoute

open SourceMatch RelationEvidence
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open HeaderRoute (Launch)
open MeteredRoute (Price)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def afterExpansion (svc : Startup.Services) : Startup.Services :=
  {svc with isFile := fun _ => false}

def expandedArgs (program : IntegratedRoute.Program pg) (svc : Startup.Services)
    (files : FailureRoute.Reads J) (args : List String) : Option (List String) :=
  match FailureRoute.expand program.candidate.code svc.isFile files (Argv.rewrite args) with
  | .ok (some replacement) => some replacement
  | _ => none

theorem expanded_args_iff (program : IntegratedRoute.Program pg) (svc : Startup.Services)
    (files : FailureRoute.Reads J) (args replacement : List String) :
    expandedArgs program svc files args = some replacement ↔
    FailureRoute.expand program.candidate.code svc.isFile files (Argv.rewrite args) = .ok (some replacement) := by
  unfold expandedArgs
  cases FailureRoute.expand program.candidate.code svc.isFile files (Argv.rewrite args) with
  | error => simp
  | ok result => cases result <;> simp

theorem expansion_input (program : IntegratedRoute.Program pg) (svc : Startup.Services)
    (files : FailureRoute.Reads J) (args replacement : List String) :
    expandedArgs program svc files args = some replacement ↔
      ∃ path contents tokens, Argv.pathToProbe (Argv.rewrite args) = some path ∧
        svc.isFile path = true ∧ files.readText path = .ok contents ∧
        FailureRoute.tokenize program.candidate.code (FailureRoute.strip program.candidate.code contents) =
          .ok tokens ∧ tokens ≠ [] ∧ replacement = (Argv.rewrite args).dropLast ++ tokens :=
  (expanded_args_iff program svc files args replacement).trans
    (FailureRoute.expanded_iff program.candidate svc.isFile files (Argv.rewrite args) replacement)

def check (program : IntegratedRoute.Program pg) (target : String) (early : Bool) (a : Limit)
    (limits : Schema.Limits) (svc : Startup.Services) (files : FailureRoute.Reads J) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match expandedArgs program svc files args with
  | none => false
  | some replacement =>
    IntegratedRoute.check program target early a limits (afterExpansion svc) replacement fs fmt io raw file claim

variable {target : String} {early : Bool} {a : Limit} {limits : Schema.Limits}
    {svc : Startup.Services} {files : FailureRoute.Reads J} {args replacement : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
    {raw : List ClockSites.Reading} {file : ByteArray} {claim : Delivery.Seen}
    {l : Launch} {p : Price} {pk : CommandTrace.Packet}

theorem check_iff (program : IntegratedRoute.Program pg) :
    check program target early a limits svc files args fs fmt io raw file claim = true ↔
      ∃ replacement, expandedArgs program svc files args = some replacement ∧
        IntegratedRoute.check program target early a limits (afterExpansion svc) replacement fs fmt
          io raw file claim = true := by
  unfold check
  cases expandedArgs program svc files args <;> simp

theorem start_projection (program : IntegratedRoute.Program pg)
    (clap : HeaderRoute.Clap svc replacement)
    (started : IntegratedRoute.start program early (afterExpansion svc) replacement fs fmt = some l) :
    Argv.Native replacement ∧ Argv.Plain replacement ∧
      svc.parseFrom replacement = some l.route.val.fields ∧
      Config.startup (Startup.configInput l.route.val.fields.options) fs fmt =
        .ok (l.route.val.cfg,l.header) ∧ l.route.val.fields.options.printConfig = early := by
  cases early with
  | true =>
    obtain ⟨_,read,prints,ready,_⟩ :=
      HeaderRoute.start_iff.mp ((IntegratedRoute.header_start program).mp started)
    obtain ⟨native,plain,_,recognized⟩ := (Entry.read_iff pg.guarded.image.loaded _ _ _).mp read
    exact ⟨native,plain,clap _ recognized,ready,prints⟩
  | false =>
    obtain ⟨route,session,rfl⟩ := (IntegratedRoute.plain_start program).mp started
    obtain ⟨read,effective,quiet,_,_,_⟩ := (Entry.derive_iff pg.guarded.image.loaded).mp
      (SourceDelivery.session_sound session)
    obtain ⟨native,plain,_,recognized⟩ := (Entry.read_iff pg.guarded.image.loaded _ _ _).mp read
    refine ⟨native,plain,clap _ recognized,(Config.startup_iff ..).mpr ⟨effective,?_⟩,quiet⟩
    change MatchRelG3Config.executableDisplay route.val.fields.options.printConfig route.val.cfg.values =
      .ok ByteArray.empty
    rw [quiet]
    rfl

def body (pg : CheckedReceipts.Program pin) (l : Launch) (pk : CommandTrace.Packet) : Emit.Script :=
  let d := RouteEnvelope.erase pk
  GuardSites.script pg.guarded.render (GuardedProcess.config pin l.route d).options
    d.reply (GuardedProcess.render pin l.route d)

/-- The actual selected startup script runs the same checked body. A
returning header write prepends its committed prefix. The plain route
goes straight to the body. -/
theorem publication (program : IntegratedRoute.Program pg)
    (expanded : expandedArgs program svc files args = some replacement)
    (clap : HeaderRoute.Clap svc replacement)
    (started : IntegratedRoute.start program early (afterExpansion svc) replacement fs fmt = some l)
    (header : early = true → (io .header l.header).fault = none) :
    Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded program.candidate svc files args fs fmt
      (fun _ _ => body pg l pk))) = IntegratedRoute.delivered pin early l io pk := by
  obtain ⟨_,_,selected,ready,printed⟩ := start_projection program clap started
  have reached := (expanded_args_iff program svc files args replacement).mp expanded
  rw [FailureRoute.guarded,Delivery.launch_expanded pg.guarded.image.delivery _ svc args replacement fs fmt
    _ reached,selected]
  simp only [Delivery.startup_exact,ready,Except.mapError,printed]
  cases early with
  | false =>
    simp only [IntegratedRoute.delivered,IntegratedRoute.result,Delivery.withHeader,Bool.false_eq_true,
      ↓reduceIte,body,GuardSites.script_exact pg.guarded.decoded]
    rfl
  | true =>
    exact (congrArg Delivery.seen (HeaderRoute.continued_trace pg.guarded l (RouteEnvelope.erase pk)
      io (header rfl))).symm

variable {σ : Type} [BEq σ] [LawfulBEq σ]

theorem complete (program : IntegratedRoute.Program pg) (digest : KeyRoute.Feed → σ) :
    check program target early a limits svc files args fs fmt io raw file claim = true ↔
      ∃ replacement l p pk, expandedArgs program svc files args = some replacement ∧
        IntegratedRoute.Agreement program digest target early a limits (afterExpansion svc) replacement
          fs fmt io raw file claim l p pk := by
  rw [check_iff]
  constructor
  · rintro ⟨replacement,expanded,checked⟩
    obtain ⟨l,p,pk,agree⟩ := (IntegratedRoute.complete program digest).mp checked
    exact ⟨replacement,l,p,pk,expanded,agree⟩
  · rintro ⟨replacement,l,p,pk,expanded,agree⟩
    exact ⟨replacement,expanded,(IntegratedRoute.complete program digest).mpr ⟨l,p,pk,agree⟩⟩

theorem observed (program : IntegratedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    (clap : ∀ replacement, expandedArgs program svc files args = some replacement →
      HeaderRoute.Clap svc replacement)
    (accepted : check program target early a limits svc files args fs fmt io raw file claim = true) :
    ∃ replacement l p pk, expandedArgs program svc files args = some replacement ∧
      IntegratedRoute.Agreement program digest target early a limits (afterExpansion svc) replacement
        fs fmt io raw file claim l p pk ∧
      Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded program.candidate svc files args fs fmt
        (fun _ _ => body pg l pk))) = claim := by
  obtain ⟨replacement,l,p,pk,expanded,agreement⟩ := (complete program digest).mp accepted
  have ⟨plan,_,header,_,_,seen,_⟩ := agreement
  have started := ((IntegratedRoute.preflight_iff program).mp plan).2.1
  exact ⟨replacement,l,p,pk,expanded,agreement,
    (publication program expanded (clap replacement expanded) started header).trans seen⟩

end RegexRel.SourceRelation.Checked.PublicationRoute
