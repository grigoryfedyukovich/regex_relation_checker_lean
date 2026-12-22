module

public import RegexRel.SourceRelation.Checked.ConfigReceipt
public import RegexRel.SourceRelation.Checked.SyntaxStartup

/-! Read relation, Syntax and commandless vectors with global options at
either command level. Selection of the actual vector and the Clap
projection are checked before configuration. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StartupVectors

open SourceMatch RelationEvidence
open MatchRelG3CliEndpoint (Options)
open RelationModel (Request)

inductive Name where
  | empty | includes | overlap | equivalent | syntax
  deriving DecidableEq

def name : String → Option Name
  | "empty" => some .empty
  | "includes" => some .includes
  | "overlap" => some .overlap
  | "equivalent" => some .equivalent
  | "syntax" => some .syntax
  | _ => none

inductive Command where
  | missing
  | syntax
  | relation (request : Request)
  deriving DecidableEq

def command : Option Name → List String → Option Command
  | none, [] => some .missing
  | some .syntax, [] => some .syntax
  | some .empty, [a] => some (.relation (.empty a))
  | some .includes, [a,b] => some (.relation (.pair .inclusion a b))
  | some .overlap, [a,b] => some (.relation (.pair .overlap a b))
  | some .equivalent, [a,b] => some (.relation (.pair .equivalence a b))
  | _, _ => none

structure Scan where
  parent : List Flags.Block := []
  child : List Flags.Block := []
  target : Option Name := none
  positional : List String := []
  pending : Option String := none
  terminated : Bool := false
  deriving DecidableEq

def withBlock (s : Scan) (b : Flags.Block) : Scan :=
  if s.target.isNone then {s with parent := b :: s.parent}
  else {s with child := b :: s.child}

def plain (s : String) : Bool := s == "-" || !s.startsWith "-"

def numberKeys : List String := ["--max-states","--timeout-ms","--max-repeat","--ci-exit-code"]

/-- Clap's integer readers accept an optional plus. Strip that prefix only
in the numeric value slot, leaving config paths and operands intact. -/
def value (key s : String) : String :=
  if numberKeys.contains key && s.startsWith "+" then (s.drop 1).toString else s

def inline (token : String) : Option (String × String) :=
  match token.splitOn "=" with
  | key :: first :: more => some (key,String.intercalate "=" (first :: more))
  | _ => none

def argument (s : Scan) (token : String) : Option Scan := do
  if let some key := s.pending then
    guard (plain token)
    return withBlock {s with pending := none} (key,some (value key token))
  else if s.terminated then
    return {s with positional := token :: s.positional}
  else if token == "--" then
    return {s with terminated := true}
  else if plain token then
    if s.target.isSome then
      return {s with positional := token :: s.positional}
    else
      let found ← name token
      return {s with target := some found}
  else if let some (key,v) := inline token then
    guard (Flags.keys.contains key && !Flags.switches.contains key)
    return withBlock s (key,some (value key v))
  else
    guard (Flags.keys.contains token)
    if Flags.switches.contains token then return withBlock s (token,none)
    else return {s with pending := some token}

def scan (argv : List String) : Option Scan :=
  argv.foldlM argument {}

/-- A global value set at command level takes priority over a global value
set at the root. Each level is checked for duplicates and invalid values
independently, including options later overridden. -/
def effective (parent child : List Flags.Block) : List Flags.Block :=
  parent.filter (fun root => !child.any (fun nested => root.1 == nested.1)) ++ child

theorem effective_child (parent child : List Flags.Block) {b : Flags.Block} (h : b ∈ child) :
    b ∈ effective parent child :=
  List.mem_append.mpr (Or.inr h)

theorem effective_parent_iff (parent child : List Flags.Block) (b : Flags.Block) :
    b ∈ effective parent child ↔ b ∈ child ∨ (b ∈ parent ∧ ∀ c ∈ child, b.1 ≠ c.1) := by
  simp only [effective,List.mem_append,List.mem_filter,Bool.not_eq_true',List.any_eq_false,
    beq_iff_eq]
  exact or_comm

def canonical (exe : String) (blocks : List Flags.Block) : Option (List String × Options) := do
  let sorted ← Flags.canonical blocks
  let options ← Argv.Syntax.readFlags (exe :: sorted)
  return (exe :: sorted,options)

structure Parsed where
  flags : List String
  options : Options
  command : Command
  deriving DecidableEq

def finish (exe : String) (s : Scan) : Option Parsed := do
  guard s.pending.isNone
  let _ ← canonical exe s.parent
  let _ ← canonical exe s.child
  let (flags,options) ← canonical exe (effective s.parent s.child)
  let cmd ← command s.target s.positional.reverse
  return ⟨flags,options,cmd⟩

def recognize (argv : List String) : Option Parsed := do
  let exe :: tail := argv | none
  let s ← scan tail
  finish exe s

theorem canonical_reads (exe : String) (bs : List Flags.Block) {flags : List String} {o : Options}
    (h : canonical exe bs = some (flags,o)) :
    ∃ list, Flags.canonical bs = some list ∧ flags = exe :: list ∧ Argv.Syntax.readFlags flags = some o := by
  obtain ⟨list,sorted,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨opts,read,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨list,sorted,rfl,read⟩

theorem finish_exact (exe : String) (s : Scan) (parsed : Parsed)
    (h : finish exe s = some parsed) :
    s.pending = none ∧
      (canonical exe s.parent).isSome ∧ (canonical exe s.child).isSome ∧
      canonical exe (effective s.parent s.child) = some (parsed.flags,parsed.options) ∧
      command s.target s.positional.reverse = some parsed.command := by
  unfold finish at h
  by_cases empty : s.pending.isNone
  · simp only [guard,empty,↓reduceIte,Bind.bind,pure,Option.bind_some] at h
    obtain ⟨_,parent,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,child,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨flags,options⟩,reached,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨cmd,chosen,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨Option.isNone_iff_eq_none.mp empty,by simp [parent],by simp [child],reached,chosen⟩
  · simp [guard,empty] at h

theorem flags_read {argv : List String} {parsed : Parsed} (h : recognize argv = some parsed) :
    Argv.Syntax.readFlags parsed.flags = some parsed.options := by
  cases argv with
  | nil => contradiction
  | cons exe argv =>
    obtain ⟨s,_,result⟩ := Option.bind_eq_some_iff.mp h
    exact (canonical_reads exe _ (finish_exact exe s parsed result).2.2.2.1).choose_spec.2.2

theorem relation_read {argv : List String} {parsed : Parsed} {rq : Request}
    (h : recognize argv = some parsed) (_r : parsed.command = .relation rq) :
    Startup.recognize (parsed.flags ++ Startup.suffix rq) = some ⟨parsed.options,rq⟩ :=
  Startup.syntax_read _ _ _ (flags_read h)

/-- A terminator reached with no pending option leaves the entire suffix
literal, even when tokens resemble recognized options or commands. -/
theorem literal_tail (s : Scan) (h : s.pending = none) (tail : List String) :
    tail.foldlM argument {s with terminated := true} =
      some {s with terminated := true, positional := tail.reverse ++ s.positional} := by
  induction tail generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldlM_cons,argument,h,ite_true,Bind.bind,pure,Option.bind_some]
    have next := ih {s with positional := t :: s.positional} h
    simpa only [h,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using next

deriving instance DecidableEq for DiagnosticRoute.ClapFields

/-- Preserve the selected data before interpreting service observations.
A commandless CLI value requires the separate missing-value observation. -/
structure Clap where
  relation : List String → Option Startup.Parsed
  missing : List String → Option DiagnosticRoute.ClapFields
  syntaxOptions : List String → Option Options

def agrees (clap : Clap) (argv : List String) (p : Parsed) : Prop :=
  match p.command with
  | .relation rq => clap.relation argv = some ⟨p.options,rq⟩
  | .missing => clap.missing argv = some ⟨p.options,false,false⟩
  | .syntax => clap.syntaxOptions argv = some p.options

instance (clap : Clap) (argv : List String) (p : Parsed) : Decidable (agrees clap argv p) := by
  unfold agrees
  split <;> infer_instance

def parse (clap : Clap) (argv : List String) : Option Parsed := do
  let p ← recognize argv
  guard (decide (agrees clap argv p))
  return p

theorem parse_iff (clap : Clap) (argv : List String) (p : Parsed) :
    parse clap argv = some p ↔ recognize argv = some p ∧ agrees clap argv p := by
  constructor
  · intro h
    obtain ⟨found,reached,same⟩ := Option.bind_eq_some_iff.mp h
    by_cases yes : agrees clap argv found
    · simp [guard,yes] at same
      exact ⟨reached.trans (congrArg some same),same ▸ yes⟩
    · simp [guard,yes] at same
  · rintro ⟨reached,matched⟩
    simp [parse,reached,guard,matched]

inductive Origin where
  | direct (rewritten : List String)
  | benchmark (replacement : ExpandedReceipt.Origin)
  deriving DecidableEq

def Origin.argv : Origin → List String
  | .direct argv => argv
  | .benchmark o => o.argv

def select (p : FailureRoute.Program cli) (clap : Clap) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (args : List String) : Option Origin :=
  let candidate := (Argv.pathToProbe (Argv.rewrite args)).any probe
  if candidate then (ExpandedReceipt.select p ⟨probe,clap.relation⟩ files args).map .benchmark
  else some (.direct (Argv.rewrite args))

theorem chosen (p : FailureRoute.Program cli) (clap : Clap) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (args : List String) {origin : Origin}
    (h : select p clap probe files args = some origin) :
    DiagnosticRoute.selection p probe files args = .ok origin.argv := by
  unfold select at h
  dsimp only at h
  split at h
  · obtain ⟨o,read,eq⟩ := Option.map_eq_some_iff.mp h
    subst origin
    exact DiagnosticRoute.selected_replacement p probe files args o.argv
      ((ExpandedReceipt.select_iff p ⟨probe,clap.relation⟩ files args o).mp read).2.2.2
  · rename_i absent
    cases h
    exact DiagnosticRoute.selected_direct p probe files args (Bool.eq_false_iff.mpr absent)

theorem selected_failure (p : FailureRoute.Program cli) (clap : Clap) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (args : List String) {message : String}
    (h : DiagnosticRoute.expand p probe files args = .error message) :
    select p clap probe files args = none := by
  cases selected : select p clap probe files args with
  | none => rfl
  | some origin =>
    have read := chosen p clap probe files args selected
    simp [DiagnosticRoute.selection,h,Except.map] at read


structure Bound (I : Type) where
  origin : Origin
  parsed : Parsed
  config : ConfigReceipt.Origin I
  deriving DecidableEq

def bind (p : FailureRoute.Program cli) (clap : Clap) (probe : String → Bool)
    (bench : DiagnosticRoute.BinaryReads J) (f : ConfigReceipt.Files I S) (args : List String) :
    Option (Bound I) := do
  guard (Entry.native args)
  let origin ← select p clap probe bench args
  guard (Entry.native origin.argv)
  let parsed ← parse clap origin.argv
  return ⟨origin,parsed,ConfigReceipt.origin f parsed.options.explicit⟩

theorem bound_exact (p : FailureRoute.Program cli) (clap : Clap) (probe : String → Bool)
    (bench : DiagnosticRoute.BinaryReads J) (f : ConfigReceipt.Files I S) (args : List String)
    {b : Bound I} (h : bind p clap probe bench f args = some b) :
    Argv.Native args ∧ Argv.Native b.origin.argv ∧
    select p clap probe bench args = some b.origin ∧
    recognize b.origin.argv = some b.parsed ∧ agrees clap b.origin.argv b.parsed ∧
    ConfigReceipt.origin f b.parsed.options.explicit = b.config := by
  unfold bind at h
  by_cases native : Entry.native args
  · simp only [guard,native,↓reduceIte,pure,Bind.bind,Option.bind_some] at h
    obtain ⟨source,selected,rest⟩ := Option.bind_eq_some_iff.mp h
    by_cases reached : Entry.native source.argv
    · simp only [reached,↓reduceIte,Option.bind_some] at rest
      obtain ⟨parsed,read,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      have fields := (parse_iff ..).mp read
      exact ⟨(Entry.native_iff _).mp native,(Entry.native_iff _).mp reached,selected,fields.1,fields.2,rfl⟩
    · simp [reached] at rest
  · simp [guard,native] at h

theorem paired_bind (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (args : List String) :
    bind p clap probe bench f args = bind q clap probe bench f args := by
  simp only [bind,select,ExpandedReceipt.paired_selection p q]

/-- The relation script takes the actual selected vector and therefore
cannot re-probe the canonical vector or a positional in the replacement. -/
theorem relation_launch (p : FailureRoute.Program cli) (delivery : Delivery.Program cli)
    (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (next : Delivery.Continue)
    {b : Bound I} {rq : Request}
    (bound : bind p clap probe bench f args = some b)
    (relation : b.parsed.command = .relation rq) :
    DiagnosticRoute.launch p delivery ⟨probe,clap.relation⟩ bench args f.service (f.format display) next =
      match Config.startup (Startup.configInput b.parsed.options) f.service (f.format display) with
      | .error error => Emit.reject error.code error.err
      | .ok (cfg,header) =>
        Delivery.withHeader delivery b.parsed.options.printConfig header (fun _ => next ⟨b.parsed.options,rq⟩ cfg) := by
  have fields := bound_exact p clap probe bench f args bound
  have actual : clap.relation b.origin.argv = some ⟨b.parsed.options,rq⟩ := by
    simpa only [agrees,relation] using fields.2.2.2.2.1
  have selected := chosen p clap probe bench args fields.2.2.1
  unfold DiagnosticRoute.selection at selected
  cases expansion : DiagnosticRoute.expand p probe bench args with
  | error msg => simp [expansion,Except.map] at selected
  | ok argv =>
    have reached : argv.getD (Argv.rewrite args) = b.origin.argv := by
      simpa only [expansion,Except.map,Except.ok.injEq] using selected
    have expanded : FailureRoute.expand p.code probe (DiagnosticRoute.reads bench) (Argv.rewrite args) =
        .ok argv := expansion
    simp only [DiagnosticRoute.launch,FailureRoute.launch,Delivery.launch,expanded,reached,actual,
      Delivery.startup_exact]
    cases Config.startup (Startup.configInput b.parsed.options) f.service (f.format display) <;> rfl

def reference : Startup.Services := ⟨fun _ => false,Flags.recognize⟩

def checkRelation {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} [DecidableEq I]
    (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (limit : BudgetedHeaders.Limit) (lim : Schema.Limits) (clap : Clap) (probe : String → Bool)
    (bench : DiagnosticRoute.BinaryReads J) (f : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (args : List String) (reported : Bound I)
    (raw : List ClockSites.Reading) (wire : ByteArray) (seen : Delivery.Seen) : Option PairedReceipt.Pair := do
  guard (decide (bind program.base.route.candidate clap probe bench f args = some reported))
  let .relation rq := reported.parsed.command | none
  guard (decide (Flags.recognize (reported.parsed.flags ++ Startup.suffix rq) =
    some ⟨reported.parsed.options,rq⟩))
  VerifiedRoute.check program target early limit lim reference
    (reported.parsed.flags ++ Startup.suffix rq) f.service (f.format display) raw wire seen

theorem relation_check_iff {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} [DecidableEq I]
    (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (limit : BudgetedHeaders.Limit) (lim : Schema.Limits) (clap : Clap) (probe : String → Bool)
    (bench : DiagnosticRoute.BinaryReads J) (f : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (args : List String) (reported : Bound I)
    (raw : List ClockSites.Reading) (wire : ByteArray) (seen : Delivery.Seen) (pair : PairedReceipt.Pair) :
    checkRelation program target early limit lim clap probe bench f display args reported raw wire seen = some pair ↔
      bind program.base.route.candidate clap probe bench f args = some reported ∧
      ∃ rq, reported.parsed.command = .relation rq ∧
        Flags.recognize (reported.parsed.flags ++ Startup.suffix rq) = some ⟨reported.parsed.options,rq⟩ ∧
        VerifiedRoute.check program target early limit lim reference
          (reported.parsed.flags ++ Startup.suffix rq) f.service (f.format display) raw wire seen = some pair := by
  unfold checkRelation
  by_cases reaches : bind program.base.route.candidate clap probe bench f args = some reported
  · cases h : reported.parsed.command with
    | missing => simp [guard,reaches]
    | «syntax» => simp [guard,reaches]
    | relation rq =>
      by_cases canonical : Flags.recognize (reported.parsed.flags ++ Startup.suffix rq) =
          some ⟨reported.parsed.options,rq⟩ <;> simp [guard,reaches,canonical]
  · simp [guard,reaches]

/-- A new argv spelling cannot turn a configuration refusal into a report
receipt by changing the supplied clock samples, report file or streams. -/
theorem config_blocks_report {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin} [DecidableEq I]
    (program : VerifiedRoute.Program pg) (target : String) (early : Bool)
    (limit : BudgetedHeaders.Limit) (lim : Schema.Limits) (clap : Clap) (probe : String → Bool)
    (bench : DiagnosticRoute.BinaryReads J) (f : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (args : List String) (reported : Bound I)
    (raw : List ClockSites.Reading) (wire : ByteArray) (seen : Delivery.Seen)
    {error : MatchCLI.Process}
    (refused : Config.startup (Startup.configInput reported.parsed.options) f.service
      (f.format display) = .error error) :
    checkRelation program target early limit lim clap probe bench f display args reported raw wire seen = none := by
  cases checked : checkRelation program target early limit lim clap probe bench f display args reported raw wire seen with
  | none => rfl
  | some pair =>
    obtain ⟨_,_,_,recognized,verified⟩ := (relation_check_iff ..).mp checked
    obtain ⟨l,p,preflight,_⟩ := (VerifiedRoute.check_iff program).mp verified
    have started := ((IntegratedRoute.preflight_iff program.base.route).mp preflight).2.1
    obtain ⟨_,_,selected,ready,_⟩ := PublicationRoute.start_projection program.base.route
      (svc := reference) (fun _ h => h) started
    have same := Option.some.inj (recognized.symm.trans selected)
    rw [← same,refused] at ready
    contradiction


def earlyScript (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original)
    (stores : Entry.Stores) (parsed : Parsed) (f : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (io : Emit.Service) : Option Emit.Script :=
  let cfg := f.service
  let fmt := f.format display
  match parsed.command with
  | .missing => DiagnosticRoute.noCommand p.startup delivery stores parsed.options cfg fmt
  | .syntax => SyntaxStartup.run p delivery stores parsed.options cfg fmt
  | .relation _ => do
    match ← StartupRoute.startup p.startup.startup.code stores parsed.options cfg fmt with
    | .error e => some (Emit.reject e.code e.err)
    | .ok (_,header) =>
      guard (parsed.options.printConfig && (io .header header).fault.isSome)
      return Delivery.withHeader delivery true header (fun _ => .unavailable)

theorem paired_early_script (p : SyntaxStartup.Program cli lib) (q : SyntaxStartup.Program other lib)
    (delivery : Delivery.Program original) (stores : Entry.Stores)
    (parsed : Parsed) (f : ConfigReceipt.Files I S)
    (display : MatchRelG3ConfigFile.ParseFailure S → String) (io : Emit.Service) :
    earlyScript p delivery stores parsed f display io = earlyScript q delivery stores parsed f display io := by
  unfold earlyScript
  cases parsed.command <;>
    simp only [DiagnosticRoute.noCommand,p.startup.startup.exactCode,q.startup.startup.exactCode,
      p.startup.exactCode,q.startup.exactCode,SyntaxStartup.run,SyntaxStartup.same_frame p q]

structure EarlyClaim (I : Type) where
  startup : Bound I
  calls : List (StartupEvidence.Action × Emit.Receipt)
  seen : Delivery.Seen
  evidence : Option ByteArray
  deriving DecidableEq

def earlyClaim (bound : Bound I) (trace : Emit.Trace) : EarlyClaim I :=
  ⟨bound,trace.events.map (fun (a,r) => (StartupEvidence.action a,r)),Delivery.seen trace,none⟩

def observeEarly (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original)
    (stores : Entry.Stores) (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading) : Option (EarlyClaim I) := do
  guard raw.isEmpty
  let started ← bind p.startup.benchmark clap probe bench f args
  let script ← earlyScript p delivery stores started.parsed f display io
  return earlyClaim started (Emit.play io script)

def checkEarly [DecidableEq I] (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original)
    (stores : Entry.Stores) (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading) (claim : EarlyClaim I) : Bool :=
  decide (observeEarly p delivery stores clap probe bench f display args io raw = some claim)

theorem early_exact [DecidableEq I] (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program original)
    (stores : Entry.Stores) (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading) (claim : EarlyClaim I) :
    checkEarly p delivery stores clap probe bench f display args io raw claim = true ↔
      raw = [] ∧ claim.evidence = none ∧
      bind p.startup.benchmark clap probe bench f args = some claim.startup ∧
      ∃ script, earlyScript p delivery stores claim.startup.parsed f display io = some script ∧
        claim = earlyClaim claim.startup (Emit.play io script) := by
  unfold checkEarly observeEarly
  simp only [decide_eq_true_eq]
  cases raw with
  | nil =>
    simp only [List.isEmpty_nil,guard,↓reduceIte,Bind.bind,pure,Option.bind_some,true_and]
    constructor
    · intro h
      obtain ⟨bound,start,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨script,ran,produced⟩ := Option.bind_eq_some_iff.mp rest
      have exactClaim := Option.some.inj produced
      subst claim
      exact ⟨rfl,start,script,ran,rfl⟩
    · rintro ⟨_,start,script,ran,eq⟩
      rw [start,Option.bind_some,ran,Option.bind_some]
      exact congrArg some eq.symm
  | cons head tail => simp [guard]

theorem paired_early (p : SyntaxStartup.Program cli lib) (q : SyntaxStartup.Program other lib)
    (delivery : Delivery.Program original) (stores : Entry.Stores)
    (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (raw : List ClockSites.Reading) :
    observeEarly p delivery stores clap probe bench f display args io raw =
      observeEarly q delivery stores clap probe bench f display args io raw := by
  simp only [observeEarly,paired_bind p.startup.benchmark q.startup.benchmark,
    paired_early_script p q]

theorem early_relation_refusal (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (next : Delivery.Continue)
    {b : Bound I} {rq : Request} {error : MatchCLI.Process}
    (bound : bind p.startup.benchmark clap probe bench f args = some b)
    (relation : b.parsed.command = .relation rq)
    (refused : Config.startup (Startup.configInput b.parsed.options) f.service (f.format display) = .error error) :
    observeEarly p delivery entry.stores clap probe bench f display args io [] =
      some (earlyClaim b (Emit.play io (Emit.reject error.code error.err))) ∧
    DiagnosticRoute.launch p.startup.benchmark delivery ⟨probe,clap.relation⟩ bench args
      f.service (f.format display) next = Emit.reject error.code error.err := by
  refine ⟨?_,?_⟩
  · have source := StartupRoute.startup_exact p.startup.startup loaded b.parsed.options f.service (f.format display)
    simp [observeEarly,guard,bound,earlyScript,relation,source,refused]
  · rw [relation_launch _ delivery clap probe bench f display args next bound relation,refused]


/-- On a pre-analysis header abort, the selected vector yields just the
committed header prefix. This holds for any source analysis continuation. -/
theorem early_header_abort (p : SyntaxStartup.Program cli lib) (delivery : Delivery.Program cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (clap : Clap) (probe : String → Bool) (bench : DiagnosticRoute.BinaryReads J)
    (f : ConfigReceipt.Files I S) (display : MatchRelG3ConfigFile.ParseFailure S → String)
    (args : List String) (io : Emit.Service) (next : Delivery.Continue)
    {b : Bound I} {rq : Request} {cfg : MatchRelG3RawNfa.NativeConfig} {header : ByteArray}
    {fault : Emit.Fault} {count : Nat}
    (bound : bind p.startup.benchmark clap probe bench f args = some b)
    (relation : b.parsed.command = .relation rq) (enabled : b.parsed.options.printConfig = true)
    (ready : Config.startup (Startup.configInput b.parsed.options) f.service (f.format display) =
      .ok (cfg,header)) (abort : io .header header = .abort fault count) :
    observeEarly p delivery entry.stores clap probe bench f display args io [] =
      some ⟨b,[(.write .header header,.abort fault count)],⟨.abort fault,header.extract 0 count,ByteArray.empty⟩,none⟩ ∧
    Delivery.seen (Emit.play io (DiagnosticRoute.launch p.startup.benchmark delivery ⟨probe,clap.relation⟩ bench args
      f.service (f.format display) next)) = ⟨.abort fault,header.extract 0 count,ByteArray.empty⟩ := by
  have source := StartupRoute.startup_exact p.startup.startup loaded b.parsed.options f.service (f.format display)
  have stopped := Delivery.header_abort delivery header (fun _ => .unavailable) io fault count abort
  refine ⟨?_,?_⟩
  · simp only [observeEarly,List.isEmpty_nil,guard,↓reduceIte,Bind.bind,pure,Option.bind_some,
      bound,earlyScript,relation,source,ready,enabled,abort,Emit.Receipt.fault,Option.isSome_some,
      Bool.true_and]
    simp [earlyClaim,stopped.1,StartupEvidence.action,Delivery.seen,Emit.stream,Emit.Site.channel,Emit.Receipt.bytes]
  · rw [relation_launch _ delivery clap probe bench f display args next bound relation,ready,enabled]
    exact (Delivery.header_abort delivery header (fun _ => next ⟨b.parsed.options,rq⟩ cfg) io fault count abort).2

end RegexRel.SourceRelation.Checked.StartupVectors
