module

public import RegexRel.SourceRelation.Checked.InlineFlags
public import RegexRel.SourceRelation.Checked.StartupVectors

/-! The benchmark probe runs exactly once. Both executable images consume the
resulting argv. A read error, configuration rejection or aborted header
finishes without calling the analysis continuation. No supplied origin,
print flag or selected vector is needed. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandStart

open SourceMatch DiagnosticRoute
open MatchRelG3CliEndpoint (Format)
open MatchRelG3RawNfa (NativeConfig)
open HeaderRoute (Launch)

set_option maxHeartbeats 720000
set_option maxRecDepth 16384

inductive Cause where
  | benchmark | config | header
  deriving DecidableEq, Repr

inductive Step where
  | stop (why : Cause) (seen : Delivery.Seen)
  | proceed (canonical : List String) (printed : Bool)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
variable {svc : Startup.Services} {files : BinaryReads J} {args : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
    {v : Step} {why : Cause} {seen : Delivery.Seen} {ordinary : List String} {early : Bool}

/-- Failure diagnostics use stderr. Header aborts only commit the prefix
of stdout that the service reports. The analysis is still unavailable. -/
def afterConfig (io : Emit.Service) (canonical : List String) (printed : Bool)
    (outcome : Except MatchCLI.Process (NativeConfig × ByteArray)) : Step :=
  match outcome with
  | .error e => .stop .config (Delivery.commit false e.code e.err (io .diagnostic e.err))
  | .ok (_,header) =>
    if printed then
      match io .header header with
      | .abort f n => .stop .header ⟨.abort f,header.extract 0 n,ByteArray.empty⟩
      | _ => .proceed canonical true
    else .proceed canonical false

/-- Child options, inline forms and positional operands are processed before
the canonical vector is constructed. The normalized parser must agree with
the computed effective options and command. -/
def normalize (argv : List String) : Option (List String) := do
  let p ← StartupVectors.recognize argv
  let .relation rq := p.command | none
  let vector := p.flags ++ Startup.suffix rq
  guard (Flags.recognize vector = some ⟨p.options,rq⟩)
  return vector

theorem normalize_iff (argv canonical : List String) :
    normalize argv = some canonical ↔
      ∃ p rq, StartupVectors.recognize argv = some p ∧ p.command = .relation rq ∧
        p.flags ++ Startup.suffix rq = canonical ∧ Flags.recognize canonical = some ⟨p.options,rq⟩ := by
  unfold normalize
  cases h : StartupVectors.recognize argv with
  | none => simp
  | some p =>
    cases k : p.command with
    | missing | «syntax» => simp [k]
    | relation rq =>
      by_cases good : Flags.recognize (p.flags ++ Startup.suffix rq) = some ⟨p.options,rq⟩
      · simp [k,guard,good]
        intro eq
        exact eq ▸ good
      · simp [k,guard,good]
        rintro rfl
        exact good

theorem decoded (argv canonical : List String) (ok : normalize argv = some canonical) :
    ∃ p rq, StartupVectors.recognize argv = some p ∧ p.command = .relation rq ∧
      Argv.Syntax.readFlags p.flags = some p.options ∧
      Startup.recognize canonical = some ⟨p.options,rq⟩ ∧
      Flags.recognize canonical = some ⟨p.options,rq⟩ := by
  obtain ⟨p,rq,parsing,kind,rfl,fields⟩ := (normalize_iff _ _).mp ok
  exact ⟨p,rq,parsing,kind,StartupVectors.flags_read parsing,
    StartupVectors.relation_read parsing kind,fields⟩

def admit (svc : Startup.Services) (argv : List String) : Option (List String) := do
  let ordinary ← normalize argv
  let typed ← Flags.recognize ordinary
  guard (decide (svc.parseFrom argv = some typed))
  return ordinary

theorem admit_iff (svc : Startup.Services) (argv ordinary : List String) :
    admit svc argv = some ordinary ↔ normalize argv = some ordinary ∧
      ∃ typed, Flags.recognize ordinary = some typed ∧ svc.parseFrom argv = some typed := by
  unfold admit
  constructor
  · intro got
    obtain ⟨vector,norm,tail⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨p,read,eq⟩ := Option.bind_eq_some_iff.mp tail
    by_cases agrees : svc.parseFrom argv = some p
    · simp [agrees] at eq
      subst vector
      exact ⟨norm,p,read,agrees⟩
    · simp [agrees] at eq
  · rintro ⟨norm,p,read,agrees⟩
    simp [norm,read,agrees]

def selected (svc : Startup.Services) (vector : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service) :
    Option Step := do
  guard (Entry.native vector)
  let canonical ← admit svc vector
  let fields ← Flags.recognize canonical
  return afterConfig io canonical fields.options.printConfig
    (Config.startup (Startup.configInput fields.options) fs fmt)

def run (pr : IntegratedRoute.Program pg) (svc : Startup.Services)
    (files : BinaryReads J) (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) : Option Step := do
  guard (Entry.native args)
  match selection pr.original svc.isFile files args with
  | .error msg =>
    let frame := (msg ++ "\n").toUTF8
    return .stop .benchmark (Delivery.commit false 2 frame (io .diagnostic frame))
  | .ok vector => selected svc vector fs fmt io

theorem selected_iff (vector : List String) :
    selected svc vector fs fmt io = some v ↔
      Argv.Native vector ∧ ∃ canonical fields,
        normalize vector = some canonical ∧ Flags.recognize canonical = some fields ∧
        svc.parseFrom vector = some fields ∧
        afterConfig io canonical fields.options.printConfig
          (Config.startup (Startup.configInput fields.options) fs fmt) = v := by
  unfold selected
  by_cases h : Entry.native vector = true
  · simp only [guard,h,↓reduceIte,pure,Bind.bind,Option.bind_some,
      (Entry.native_iff _).mp h,true_and]
    constructor
    · intro ok
      obtain ⟨c,pass,e⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨norm,f,recognized,parsed⟩ := (admit_iff ..).mp pass
      exact ⟨c,f,norm,recognized,parsed,by simpa [recognized] using e⟩
    · rintro ⟨c,f,norm,recognized,parsed,rfl⟩
      rw [(admit_iff ..).mpr ⟨norm,f,recognized,parsed⟩]
      simp [recognized]
  · simp [guard,h,← Entry.native_iff]

theorem run_iff (pr : IntegratedRoute.Program pg) :
    run pr svc files args fs fmt io = some v ↔ Argv.Native args ∧
    ((∃ msg, selection pr.original svc.isFile files args = .error msg ∧
      let frame := (msg ++ "\n").toUTF8
      Step.stop .benchmark (Delivery.commit false 2 frame (io .diagnostic frame)) = v) ∨
     ∃ vector, selection pr.original svc.isFile files args = .ok vector ∧
       selected svc vector fs fmt io = some v) := by
  unfold run
  by_cases h : Entry.native args = true
  · cases pick : selection pr.original svc.isFile files args <;>
      simp [guard,h,(Entry.native_iff _).mp h]
  · simp [guard,h,← Entry.native_iff]

theorem proceed_iff (pr : IntegratedRoute.Program pg) :
    run pr svc files args fs fmt io = some (.proceed ordinary early) ↔
    Argv.Native args ∧ ∃ vector fields cfg header,
      selection pr.original svc.isFile files args = .ok vector ∧ Argv.Native vector ∧
      normalize vector = some ordinary ∧ Flags.recognize ordinary = some fields ∧
      svc.parseFrom vector = some fields ∧
      Config.startup (Startup.configInput fields.options) fs fmt = .ok (cfg,header) ∧
      fields.options.printConfig = early ∧ (early = true → (io .header header).fault = none) := by
  rw [run_iff]
  constructor
  · rintro ⟨native,(⟨msg,_,h⟩ | ⟨vector,pick,passed⟩)⟩
    · contradiction
    obtain ⟨bounds,c,f,norm,typed,actual,out⟩ := (selected_iff _).mp passed
    cases config : Config.startup (Startup.configInput f.options) fs fmt with
    | error => simp [afterConfig,config] at out
    | ok pair =>
      obtain ⟨cfg,header⟩ := pair
      cases showHeader : f.options.printConfig <;> cases device : io .header header <;>
        simp [afterConfig,config,showHeader,device] at out <;>
        obtain ⟨rfl,rfl⟩ := out <;>
        exact ⟨native,vector,f,cfg,header,pick,bounds,norm,typed,actual,config,
          showHeader,by simp [device,Emit.Receipt.fault]⟩
  · rintro ⟨native,vector,f,cfg,header,pick,bounds,norm,typed,actual,config,prn,clear⟩
    refine ⟨native,.inr ⟨vector,pick,(selected_iff _).mpr
      ⟨bounds,ordinary,f,norm,typed,actual,?_⟩⟩⟩
    cases early <;> cases dev : io .header header <;>
      simp_all only [afterConfig,Emit.Receipt.fault,↓reduceIte,reduceCtorEq,imp_self,
        forall_const,false_implies]

def original (pr : IntegratedRoute.Program pg) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (next : Delivery.Continue) :=
  Delivery.seen (Emit.play io (launch pr.original pg.guarded.image.delivery svc files args fs fmt next))

def guarded (pr : IntegratedRoute.Program pg) (svc : Startup.Services) (files : BinaryReads J)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (next : Delivery.Continue) :=
  Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded pr.candidate svc
    (reads files) args fs fmt next))

theorem same_script (pr : IntegratedRoute.Program pg) (next : Delivery.Continue) :
    guarded pr svc files args fs fmt io next = original pr svc files args fs fmt io next := by
  rw [guarded,original,paired_launch pg.guarded pr.original]

theorem vector_launch (pr : IntegratedRoute.Program pg) (next : Delivery.Continue)
    {vector : List String} {f : Startup.Parsed}
    (pick : selection pr.original svc.isFile files args = .ok vector)
    (actual : svc.parseFrom vector = some f) :
    original pr svc files args fs fmt io next =
      Delivery.seen (Emit.play io
        (match Config.startup (Startup.configInput f.options) fs fmt with
        | .error e => Emit.reject e.code e.err
        | .ok (cfg,header) => Delivery.withHeader pg.guarded.image.delivery f.options.printConfig
            header (fun _ => next f cfg))) := by
  unfold selection at pick
  cases h : expand pr.original svc.isFile files args with
  | error => simp [h,Except.map] at pick
  | ok replacement =>
    simp [h,Except.map] at pick
    subst vector
    unfold expand at h
    simp only [original,launch,FailureRoute.launch,Delivery.launch,h,actual,Delivery.startup_exact]
    cases Config.startup (Startup.configInput f.options) fs fmt <;> rfl

theorem stopped (pr : IntegratedRoute.Program pg)
    (ok : run pr svc files args fs fmt io = some (.stop why seen)) :
    ∀ left right, original pr svc files args fs fmt io left = seen ∧
      guarded pr svc files args fs fmt io right = seen := by
  suffices all : ∀ next, original pr svc files args fs fmt io next = seen by
    exact fun left right => ⟨all left,(same_script pr right).trans (all right)⟩
  intro next
  obtain ⟨_,(⟨msg,pick,eq⟩|⟨vector,pick,h⟩)⟩ := (run_iff pr).mp ok
  · unfold selection at pick
    cases hx : expand pr.original svc.isFile files args with
    | ok => simp [hx,Except.map] at pick
    | error e =>
      simp [hx,Except.map] at pick
      subst e
      cases eq
      exact FailureRoute.launch_failure pr.original pg.guarded.image.delivery svc
        (reads files) args fs fmt next io hx
  · obtain ⟨_,c,f,_,_,actual,out⟩ := (selected_iff _).mp h
    rw [vector_launch pr next pick actual]
    cases config : Config.startup (Startup.configInput f.options) fs fmt with
    | error e =>
      simp only [config,afterConfig] at out
      cases out
      exact Delivery.rejection e.code e.err io
    | ok pair =>
      obtain ⟨cfg,header⟩ := pair
      cases printed : f.options.printConfig with
      | false => simp [afterConfig,config,printed] at out
      | true =>
        cases device : io .header header <;> simp [afterConfig,config,printed,device] at out
        obtain ⟨rfl,rfl⟩ := out
        exact (Delivery.header_abort _ _ _ _ _ _ device).2

theorem continuation (pr : IntegratedRoute.Program pg) {l : Launch}
    (screen : run pr svc files args fs fmt io = some (.proceed ordinary early))
    (started : IntegratedRoute.start pr early InlineFlags.reference ordinary fs fmt = some l) :
    (early = true → (io .header l.header).fault = none) ∧
    ∀ next, original pr svc files args fs fmt io next =
      Delivery.seen (Emit.play io (Delivery.withHeader pg.guarded.image.delivery early l.header
        (fun _ => next l.route.val.fields l.route.val.cfg))) := by
  obtain ⟨_,vector,f,cfg,header,pick,_,_,typed,actual,config,prn,clear⟩ := (proceed_iff pr).mp screen
  obtain ⟨_,_,canonical,ready,_⟩ := PublicationRoute.start_projection pr
    (svc := InlineFlags.reference) (fun _ h => h) started
  have eq := Option.some.inj (typed.symm.trans canonical)
  subst f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (config.symm.trans ready))
  refine ⟨clear,fun next => ?_⟩
  rw [vector_launch pr next pick actual,ready,prn]

end RegexRel.SourceRelation.Checked.CommandStart
