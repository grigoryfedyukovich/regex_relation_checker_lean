module

public import RegexRel.SourceRelation.Checked.StartupVectors
public import RegexRel.SourceRelation.Checked.DispatchRoute

/-! The original vector is guarded, recognized, and compared with the result
of the foreign parser on that very vector. The same fields drive the checked
configuration loader and command branches. The ordinary branch bypasses the
configuration serializer. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CanonicalEntry

open SourceMatch
open MatchRelG3CliEndpoint (Format defaultSelection defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)
open RelationModel (Request)

structure Program (pin : Canonical.Capture) where
  command : CommandTrace.Program pin
  startup : StartupRoute.Program pin.mir command.cli

def load (command : CommandTrace.Program pin) : Option (Program pin) := do
  return ⟨command, ← StartupRoute.decode pin.mir command.cli⟩

def recognize (argv : List String) : Option Startup.Parsed := do
  let fields ← StartupVectors.recognize argv
  let .relation request := fields.command | none
  return ⟨fields.options,request⟩

theorem recognize_iff (argv : List String) (fields : Startup.Parsed) :
    recognize argv = some fields ↔
      ∃ parsed, StartupVectors.recognize argv = some parsed ∧
        parsed.command = .relation fields.request ∧ parsed.options = fields.options := by
  unfold recognize
  cases h : StartupVectors.recognize argv with
  | none => simp
  | some parsed =>
    cases k : parsed.command with
    | missing | «syntax» => simp [k]
    | relation request =>
      obtain ⟨options,req⟩ := fields
      simp [k,eq_comm,and_comm]

/-- The external parser agreement concerns only the recognized projection.
Probe and rewrite decisions still use the original arguments. -/
structure Ordinary (svc : Startup.Services) (argv : List String) (fields : Startup.Parsed) : Prop where
  native : Argv.Native argv
  plain : Argv.Plain argv
  probe : ∀ path, Argv.pathToProbe argv = some path → svc.isFile path = false
  recognized : recognize argv = some fields
  clap : svc.parseFrom argv = some fields

def read (p : Program pin) (svc : Startup.Services) (argv : List String) : Option Startup.Parsed := do
  guard (Entry.native argv)
  let copied ← Entry.copyArgs p.command.entry.args argv
  guard (Entry.original p.command.entry.args svc copied)
  let fields ← recognize copied
  guard (decide (svc.parseFrom copied = some fields))
  return fields

theorem read_iff (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fields : Startup.Parsed) :
    read p svc argv = some fields ↔ Ordinary svc argv fields := by
  constructor
  · intro h
    obtain ⟨_,native,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨copied,copy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,probe,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨selected,recognized,h⟩ := Option.bind_eq_some_iff.mp h
    have ok : svc.parseFrom copied = some selected ∧ selected = fields := by
      by_cases same : svc.parseFrom copied = some selected
      · exact ⟨same, by simpa [guard,same] using h⟩
      · simp [guard,same] at h
    obtain ⟨plain,rfl⟩ := (Entry.copy_exact p.command.loaded ..).mp copy
    obtain ⟨clap,rfl⟩ := ok
    exact ⟨(Entry.native_iff _).mp (by simpa [guard] using native),plain,
      (Entry.original_exact p.command.loaded ..).mp (by simpa [guard] using probe),recognized,clap⟩
  · intro h
    simp [read,guard,(Entry.native_iff _).mpr h.native,
      (Entry.copy_exact p.command.loaded argv argv).mpr ⟨h.plain,rfl⟩,
      (Entry.original_exact p.command.loaded ..).mpr h.probe,h.recognized,h.clap]

theorem Ordinary.no_expansion {svc : Startup.Services} {argv : List String}
    {fields : Startup.Parsed} (h : Ordinary svc argv fields) :
    (Argv.pathToProbe (Argv.rewrite argv)).any svc.isFile = false := by
  rw [Argv.rewrite_plain h.plain]
  cases path : Argv.pathToProbe argv with
  | none => rfl
  | some file => simp [Option.any,h.probe file path]

theorem Ordinary.decoded {svc : Startup.Services} {argv : List String} {fields : Startup.Parsed}
    (h : Ordinary svc argv fields) : Startup.decode svc argv = some fields := by
  simp only [Startup.decode,Argv.rewrite_plain h.plain]
  cases path : Argv.pathToProbe argv with
  | none => simpa [path,Option.any] using h.clap
  | some file => simp [Option.any,h.probe file path,h.clap]

def select (p : Program pin) (fields : Startup.Parsed) (cfg : NativeConfig) :
    Option SourceDelivery.Launch := do
  let ci ← Entry.select p.command.entry cfg fields
  if h : cfg.alphabet = .ascii ∧ 0 < cfg.cap.toNat then
    return ⟨⟨fields,cfg,ci⟩,rfl,h⟩
  else none

theorem select_iff (p : Program pin) (fields : Startup.Parsed) (cfg : NativeConfig)
    (l : SourceDelivery.Launch) :
    select p fields cfg = some l ↔
      fields = l.val.fields ∧ cfg = l.val.cfg ∧ Entry.select p.command.entry cfg fields = some l.val.ci := by
  constructor
  · intro h
    obtain ⟨ci,selected,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact ⟨rfl,rfl,selected⟩
    · contradiction
  · rintro ⟨rfl,rfl,selected⟩
    simp [select,selected,l.property.2]

def run (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) : Option (Except MatchCLI.Process SourceDelivery.Launch) := do
  let fields ← read p svc argv
  guard (!fields.options.printConfig)
  match ← StartupRoute.startup p.startup.code p.command.entry.stores fields.options fs fmt with
  | .error reason => return .error reason
  | .ok (cfg,_) => return .ok (← select p fields cfg)

variable {p : Program pin} {svc : Startup.Services} {argv : List String}
    {fs : Services I S} {fmt : Format I S} {l : SourceDelivery.Launch}
    {reason : MatchCLI.Process}

theorem run_ok_iff :
    run p svc argv fs fmt = some (.ok l) ↔
      Ordinary svc argv l.val.fields ∧ Entry.Effective l.val.cfg fs l.val.fields.options ∧
      l.val.fields.options.printConfig = false ∧
      l.val.fields.options.selection = defaultSelection ∧
      MatchCLI.configure (l.val.fields.options.rule.getD defaultRule) l.val.cfg.ciExit.toInt = some l.val.ci := by
  unfold run
  simp only [StartupRoute.startup_exact p.startup p.command.loaded,Bind.bind,Option.bind_some]
  constructor
  · intro ok
    obtain ⟨fields,r,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,gate,ok⟩ := Option.bind_eq_some_iff.mp ok
    have silent : fields.options.printConfig = false := by simpa [guard] using gate
    cases h : Config.startup (Startup.configInput fields.options) fs fmt with
    | error => simp [h] at ok
    | ok pair =>
      obtain ⟨cfg,header⟩ := pair
      rw [h] at ok
      change (select p fields cfg).bind (fun out => some (Except.ok (ε := MatchCLI.Process) out)) = some (.ok l) at ok
      obtain ⟨other,sl,eq⟩ := Option.bind_eq_some_iff.mp ok
      have same := Except.ok.inj (Option.some.inj eq)
      subst other
      obtain ⟨rfl,rfl,d⟩ := (select_iff ..).mp sl
      obtain ⟨_,backend,_,ci⟩ := (Entry.select_iff p.command.loaded ..).mp d
      have started : Startup.start svc argv fs fmt = some (.ok (l.val.fields,l.val.cfg,ByteArray.empty)) := by
        obtain ⟨_,display⟩ := (Config.startup_ok ..).mp h
        have empty : header = ByteArray.empty := by
          simpa [Startup.configInput,silent,MatchRelG3Config.executableDisplay,eq_comm] using display
        subst header
        simp [Startup.start,((read_iff ..).mp r).decoded,h,Except.map]
      exact ⟨(read_iff ..).mp r,(Startup.start_exact ((read_iff ..).mp r).decoded silent).mp started,
        silent,backend,ci⟩
  · rintro ⟨ordinary,effective,silent,backend,ci⟩
    have started := (Startup.start_exact ordinary.decoded silent (cfg := l.val.cfg) (fmt := fmt)).mpr effective
    have config : Config.startup (Startup.configInput l.val.fields.options) fs fmt =
        .ok (l.val.cfg,ByteArray.empty) := by
      cases h : Config.startup (Startup.configInput l.val.fields.options) fs fmt <;>
        simp [Startup.start,ordinary.decoded,h,Except.map] at started
      · rename_i pair
        obtain ⟨rfl,rfl⟩ := started
        rfl
    have selected := (Entry.select_iff p.command.loaded ..).mpr ⟨silent,backend,l.property.2.1,ci⟩
    simp [(read_iff ..).mpr ordinary,guard,silent,config,(select_iff ..).mpr ⟨rfl,rfl,selected⟩]

theorem run_error_iff :
    run p svc argv fs fmt = some (.error reason) ↔
      ∃ fields, Ordinary svc argv fields ∧ fields.options.printConfig = false ∧
        Config.startup (Startup.configInput fields.options) fs fmt = .error reason := by
  unfold run
  simp only [StartupRoute.startup_exact p.startup p.command.loaded,Bind.bind,Option.bind_some]
  constructor
  · intro ok
    obtain ⟨fields,r,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,gate,ok⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨fields,(read_iff ..).mp r,by simpa [guard] using gate,?_⟩
    cases h : Config.startup (Startup.configInput fields.options) fs fmt with
    | error => simpa [h] using ok
    | ok pair =>
      obtain ⟨cfg,header⟩ := pair
      rw [h] at ok
      change (select p fields cfg).bind (fun out => some (Except.ok (ε := MatchCLI.Process) out)) = some (.error reason) at ok
      obtain ⟨value,_,impossible⟩ := Option.bind_eq_some_iff.mp ok
      have bad : Except.ok (ε := MatchCLI.Process) value = Except.error reason := Option.some.inj impossible
      cases bad
  · rintro ⟨fields,r,quiet,h⟩
    simp [(read_iff ..).mpr r,guard,quiet,h]

theorem source (ok : run p svc argv fs fmt = some (.ok l)) :
    Startup.start svc argv fs fmt = some (.ok (l.val.fields,l.val.cfg,ByteArray.empty)) ∧
    Startup.Settings (SourceDelivery.base pin io l).options l.val.fields.options l.val.cfg ∧
    Dispatch.read (Dispatch.tokens l.val.fields.request) = some l.val.fields.request ∧
    Entry.dispatch p.command.entry.sites l.val.fields.request = true := by
  obtain ⟨ordinary,writes,silent,backend,ci⟩ := run_ok_iff.mp ok
  exact ⟨(Startup.start_exact ordinary.decoded silent).mpr writes,
    ⟨backend,l.property.2.1,rfl,rfl,ci⟩,Dispatch.read_tokens _,
    Entry.dispatch_exact p.command.loaded _⟩

theorem agrees (l : SourceDelivery.Launch) (io : Emit.Service)
    (ctx : Canonical.Context) (request : Request) :
    Entry.agrees ctx request l.val = true ↔
      request = l.val.fields.request ∧ ctx.cfg = l.val.cfg ∧
        ctx.options.json = (SourceDelivery.base pin io l).options.json ∧
        ctx.options.stats = (SourceDelivery.base pin io l).options.stats ∧
        ctx.options.ci = l.val.ci := by
  rw [Entry.agrees_iff]
  exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.1,h.2.2.2.1,h.2.2.2.2.symm⟩,
    fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.1,h.2.2.2.1,h.2.2.2.2.symm⟩⟩

theorem reversed (l : SourceDelivery.Launch)
    {k : RustSearchMachine.ProductQuery} {a b : String}
    (operands : l.val.fields.request = .pair k a b) (different : a ≠ b) (ctx : Canonical.Context) :
    Entry.agrees ctx (.pair k b a) l.val = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have eq := (Entry.agrees_iff.mp bad).1
  rw [operands] at eq
  injection eq with _ left _
  contradiction

theorem wrong_policy (l : SourceDelivery.Launch) (ctx : Canonical.Context)
    (differs : l.val.cfg.policy ≠ ctx.cfg.policy) (req : Request) :
    Entry.agrees ctx req l.val = false := by
  apply Bool.eq_false_iff.mpr
  intro compatible
  exact differs (congrArg (·.policy) (Entry.agrees_iff.mp compatible).2.1)

/-- Follow the CLI receiver and metadata dispatch after the entry has chosen
its policy and preserved both operand positions. -/
def dispatch (p : Program pin) (image : DispatchRoute.Image pin.mir p.command.cli)
    (l : SourceDelivery.Launch) : Option (ReceiverRoute.Trace × DispatchRoute.MetadataTrace) :=
  DispatchRoute.resolve image true (SourceDelivery.base pin Emit.good l).route l.val.fields.request

theorem dispatch_bound (p : Program pin) (image : DispatchRoute.Image pin.mir p.command.cli)
    (l : SourceDelivery.Launch) :
    ∃ trace metadata,
      dispatch p image l = some (trace,metadata) ∧
      trace.arguments = CallRoute.operands l.val.fields.request ∧
      ReceiverRoute.DispatchContract image.tables.expression trace := by
  refine ⟨_,_,DispatchRoute.resolve_exact image true _,rfl,?_⟩
  exact DispatchRoute.used_slots image true l.val.fields.request

end RegexRel.SourceRelation.Checked.CanonicalEntry
