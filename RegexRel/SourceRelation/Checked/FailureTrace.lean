module

public import RegexRel.SourceRelation.Checked.SourceDelivery

/-! Check the early return of the original parser, as reached by the
executable. The unsupported branch has a parser elapsed read but no graph
construction. A syntax error has no elapsed read. Each elapsed event must
refer to the register saved by the corresponding invocation of now.
The service contracts are Clap agreement, no file expansion for ordinary
argv, configuration bytes, successful formatting and aggregate write
receipts. The readings are external, including their absolute clock base. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FailureTrace

open SourceMatch
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open ClockSites (Reading)
open Delivery (Elapsed)
open Publication (Options)

structure Arm where
  syntaxPc : Nat
  unsupportedPc : Nat
  borrow : Nat
  deriving DecidableEq, Repr

structure Sites where
  unary : Arm
  left : Arm
  right : Arm
  durationArg : Nat
  elapsedReg : Nat
  deriving DecidableEq, Repr

def canonicalSites : Sites := ⟨⟨8,7,4⟩,⟨17,16,18⟩,⟨26,25,18⟩,5,33⟩

/-- Parser return tags, projections, PartialEq and conversions into
AnalyzeError. Probe only the reached operands and their continuations. -/
def anchors : List (Nat × String) := [
  (10915, r#"        _20 = parse(copy _2, copy _4) -> [return: bb11, unwind unreachable];"#),
  (10919, r#"        _21 = discriminant(_20);"#),
  (10920, r#"        switchInt(move _21) -> [0: bb14, 1: bb13, otherwise: bb12];"#),
  (10928, r#"        _24 = &((_20 as Err).0: parser::FrontendError);"#),
  (10929, r#"        _26 = &((*_24).0: parser::FrontendErrorKind);"#),
  (10930, r#"        _27 = const analysis::analyze_binary_with_backend::promoted[0];"#),
  (10931, r#"        _25 = <FrontendErrorKind as PartialEq>::eq(move _26, move _27) -> [return: bb15, unwind unreachable];"#),
  (10935, r#"        _22 = move ((_20 as Ok).0: ast::Expr);"#),
  (10936, r#"        _19 = move _22;"#),
  (10937, r#"        _35 = parse(copy _3, copy _4) -> [return: bb21, unwind unreachable];"#),
  (10952, r#"        _32 = move ((_20 as Err).0: parser::FrontendError);"#),
  (10953, r#"        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];"#),
  (10971, r#"        _36 = discriminant(_35);"#),
  (10972, r#"        switchInt(move _36) -> [0: bb23, 1: bb22, otherwise: bb12];"#),
  (10976, r#"        _39 = &((_35 as Err).0: parser::FrontendError);"#),
  (10977, r#"        _41 = &((*_39).0: parser::FrontendErrorKind);"#),
  (10978, r#"        _42 = const analysis::analyze_binary_with_backend::promoted[1];"#),
  (10979, r#"        _40 = <FrontendErrorKind as PartialEq>::eq(move _41, move _42) -> [return: bb24, unwind unreachable];"#),
  (11001, r#"        _47 = move ((_35 as Err).0: parser::FrontendError);"#),
  (11002, r#"        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];"#),
  (11277, r#"        _6 = parse(copy _1, copy _2) -> [return: bb2, unwind unreachable];"#),
  (11281, r#"        _7 = discriminant(_6);"#),
  (11282, r#"        switchInt(move _7) -> [0: bb5, 1: bb4, otherwise: bb3];"#),
  (11290, r#"        _10 = &((_6 as Err).0: parser::FrontendError);"#),
  (11291, r#"        _12 = &((*_10).0: parser::FrontendErrorKind);"#),
  (11292, r#"        _13 = const analysis::analyze_empty_with_backend::promoted[0];"#),
  (11293, r#"        _11 = <FrontendErrorKind as PartialEq>::eq(move _12, move _13) -> [return: bb6, unwind unreachable];"#),
  (11316, r#"        _19 = move ((_6 as Err).0: parser::FrontendError);"#),
  (11317, r#"        _20 = <FrontendError as Into<AnalyzeError>>::into(copy _19) -> [return: bb11, unwind unreachable];"#),
  (16116, r#"        _33 = Duration::as_millis(move _34) -> [return: bb11, unwind unreachable];"#),
  (16120, r#"        _35 = <Timings as Default>::default() -> [return: bb12, unwind unreachable];"#),
  (16125, r#"        _37 = &mut _32;"#),
  (16126, r#"        _36 = Timings::refresh_total(move _37) -> [return: bb13, unwind unreachable];"#)]

def arm (ls : Array String) (pc reg borrowLine ptr : Nat) : Option Arm := do
  let branches ← Trust.Parser.branchPairs [← ls[pc-1]?] reg
  let [("0",no),("otherwise",yes)] := branches | none
  let source ← ClockSites.reg ls ⟨borrowLine,"        _" ++ toString ptr ++ " = &_",";"⟩
  return ⟨no,yes,source⟩

def candidate (lib : String) : Option Sites := do
  let ls := (Artifact.rows lib).toArray
  guard (ClockSites.fixed ls anchors)
  return ⟨← arm ls 11304 11 11311 18, ← arm ls 10941 25 10947 31,
    ← arm ls 10990 40 10996 46, ← ClockSites.reg ls ⟨16115, "        _34 = &_",";"⟩,
    ← ClockSites.reg ls ⟨16124, "        _32 = Timings { parsing_ms: move _",
    ", automata_build_ms: copy (_35.1: u128), backend_ms: copy (_35.2: u128), witness_extraction_ms: copy (_35.3: u128), witness_validation_ms: copy (_35.4: u128), rendering_ms: copy (_35.5: u128), total_ms: copy (_35.6: u128) };"⟩⟩

structure Program (pin : Canonical.Capture) where
  cmd : CommandTrace.Program pin
  sites : Sites
  selected : candidate pin.mir = some sites
  layout : sites = canonicalSites
  sides : Delivery.Labels
  literals : Delivery.readLabels pin.mir = some sides
  expected : sides = Delivery.labels
  blocks : Diagnostics.check pin.mir = true

variable {pin : Canonical.Capture}

def load (cmd : CommandTrace.Program pin) : Option (Program pin) :=
  match h : candidate pin.mir with
  | none => none
  | some sites =>
    match l : Delivery.readLabels pin.mir with
    | none => none
    | some sides =>
      if check : sites = canonicalSites ∧ sides = Delivery.labels ∧ Diagnostics.check pin.mir = true
      then some ⟨cmd,sites,h,check.1,sides,l,check.2.1,check.2.2⟩ else none

theorem load_iff (cmd : CommandTrace.Program pin) :
    (∃ p, load cmd = some p) ↔
      candidate pin.mir = some canonicalSites ∧
      Delivery.readLabels pin.mir = some Delivery.labels ∧ Diagnostics.check pin.mir = true := by
  constructor
  · rintro ⟨p,_⟩
    exact ⟨p.layout ▸ p.selected,p.expected ▸ p.literals,p.blocks⟩
  · rintro ⟨h,l,b⟩
    unfold load
    split
    · grind
    · split
      · grind
      · split
        · exact ⟨_,rfl⟩
        · grind

theorem anchored (p : Program pin) {line : Nat} {row : String} (mem : (line,row) ∈ anchors) :
    (Artifact.rows pin.mir).toArray[line - 1]? = some row := by
  have ok := p.selected
  unfold candidate at ok
  obtain ⟨_,passed,_⟩ := Option.bind_eq_some_iff.mp ok
  apply ClockSites.fixed_exact _ mem
  by_contra miss
  simp [guard,miss] at passed

def Sites.armAt (s : Sites) : Side → Arm
  | .regex => s.unary
  | .left => s.left
  | .right => s.right

def splitError (s : Sites) (labels : Delivery.Labels) (side : Side) (error : FrontendError) :
    Option FrontendFailure :=
  let branch := s.armAt side
  let pc := if error.kind = .unsupported then branch.unsupportedPc else branch.syntaxPc
  match side,pc with
  | .regex,7 => some (.unsupported labels.unary error)
  | .regex,8 => some (.input .regex error)
  | .left,16 => some (.unsupported labels.left error)
  | .left,17 => some (.input .left error)
  | .right,25 => some (.unsupported labels.right error)
  | .right,26 => some (.input .right error)
  | _,_ => none

theorem split_exact (p : Program pin) (side : Side) (error : FrontendError) :
    splitError p.sites p.sides side error = some (frontendFailure side error) := by
  rw [p.layout,p.expected]
  cases side <;> by_cases kind : error.kind = .unsupported <;>
    simp only [splitError,frontendFailure,kind,↓reduceIte] <;> rfl

/-- Return only from a failed parse. Each checked parser call is made
once. A first failure skips the second operand. -/
def parse (p : Program pin) (cfg : NativeConfig) : Request → Option FrontendFailure
  | .empty t => do
    let .error e ← Trust.ClassEscape.parse p.cmd.pipeline.parser cfg t | none
    splitError p.sites p.sides .regex e
  | .pair _ l r => do
    match ← Trust.ClassEscape.parse p.cmd.pipeline.parser cfg l with
    | .error e => splitError p.sites p.sides .left e
    | .ok _ =>
      let .error e ← Trust.ClassEscape.parse p.cmd.pipeline.parser cfg r | none
      splitError p.sites p.sides .right e

def wide : Request → Bool
  | .empty s => decide (s.utf8ByteSize < 2^64)
  | .pair _ a b => decide (a.utf8ByteSize < 2^64 ∧ b.utf8ByteSize < 2^64)

theorem wide_iff (x : Request) : wide x = true ↔ Observed.InRange x := by
  cases x <;> simp [wide,Observed.InRange]

theorem parse_iff (p : Program pin) (cfg : NativeConfig) (x : Request)
    (e : FrontendFailure) (width : Observed.InRange x) :
    parse p cfg x = some e ↔ Diagnostics.FirstFailure cfg x e := by
  cases x with
  | empty t =>
    cases h : Parse.run cfg t <;>
      simp [parse,Trust.ClassEscape.parse_exact _ _ t width,h,
        Diagnostics.FirstFailure,split_exact,eq_comm]
  | pair k l r =>
    obtain ⟨wl,wr⟩ := width
    cases left : Parse.run cfg l <;> cases right : Parse.run cfg r <;>
      simp [parse,Trust.ClassEscape.parse_exact _ _ l wl,Trust.ClassEscape.parse_exact _ _ r wr,
        left,right,Diagnostics.FirstFailure,split_exact,eq_comm]

def origins (p : Program pin) (side : Side) (json : Bool) (a c : Nat) :
    Option (Nat × Nat) := do
  let enter := if side = .regex then p.cmd.clock.one else p.cmd.clock.two
  let parsing ← ClockSites.load (p.sites.armAt side).borrow [(enter.parse.saved,a)]
  let timer := (ClockSites.renderer p.cmd.clock json).timer
  let render ← ClockSites.load timer.loaded [(timer.saved,c)]
  return (parsing,render)

theorem origins_exact (p : Program pin) (side : Side) (json : Bool) (a c : Nat) :
    origins p side json a c = some (a,c) := by
  unfold origins
  rw [p.layout,(ClockSites.decode_iff.mp p.cmd.sites).2]
  cases side <;> cases json <;> rfl

def storeDurations (p : Program pin) (json : Bool) (t : Elapsed) : Option Elapsed := do
  let arg ← ClockSites.load p.sites.durationArg [(5,t.parse)]
  let parseMs ← ClockSites.load p.sites.elapsedReg [(33,arg)]
  guard ((ClockSites.renderer p.cmd.clock json).write == 5)
  return ⟨parseMs,t.render⟩

theorem stores_exact (p : Program pin) (json : Bool) (t : Elapsed) :
    storeDurations p json t = some t := by
  unfold storeDurations
  rw [p.layout,(ClockSites.decode_iff.mp p.cmd.sites).2]
  cases json <;> rfl

/-- Execute both total refreshes, first in the library and then after
the chosen CLI renderer. The first refresh is not a timing input. -/
def update (p : Program pin) (json : Bool) (elapsed : Elapsed) : Option Elapsed := do
  let t ← storeDurations p json elapsed
  let fields : MatchJSON.Phases := ⟨t.parse,0,0,0,0⟩
  let initial ← ClockSites.refresh p.cmd.clock fields 0 0
  let _ ← ClockSites.refresh p.cmd.clock fields t.render initial
  return t

theorem update_exact (p : Program pin) (json : Bool) (t : Elapsed) :
    update p json t = if t.parse + t.render < 2^128 then some t else none := by
  simp only [update,stores_exact,Bind.bind,Option.bind_some,
    ClockSites.refresh_exact p.cmd.sites,MatchJSON.sum,Nat.add_zero]
  by_cases first : t.parse < 2^128
  · by_cases last : t.parse + t.render < 2^128 <;> simp only [first,last,↓reduceIte] <;> rfl
  · have no : ¬ (t.parse + t.render < 2^128) := by omega
    simp only [first,no,↓reduceIte]; rfl

def read (p : Program pin) (json : Bool) : FrontendFailure → List Reading → Option Elapsed
  | .input .., [⟨.parseStart,_,none⟩] => some ⟨0,0⟩
  | .unsupported side _, [⟨.parseStart,a,none⟩,⟨.parseEnd,b,s⟩,
      ⟨.renderStart,c,none⟩,⟨.renderEnd,d,t⟩] => do
    let (x,y) ← origins p side json a c
    if s = some x ∧ t = some y ∧ x ≤ b ∧ b ≤ y ∧ y ≤ d then
      update p json ⟨Clock.millis x b,Clock.millis y d⟩
    else none
  | _,_ => none

inductive ObservedTime : FrontendFailure → List Reading → Elapsed → Prop where
  | malformed (s e a) : ObservedTime (.input s e) [⟨.parseStart,a,none⟩] ⟨0,0⟩
  | unsupported (s e) {a b c d} (ok : Delivery.ordered a b c d) :
    ObservedTime (.unsupported s e) [⟨.parseStart,a,none⟩,⟨.parseEnd,b,some a⟩,
      ⟨.renderStart,c,none⟩,⟨.renderEnd,d,some c⟩] ⟨Clock.millis a b,Clock.millis c d⟩

variable {failure : FrontendFailure} {raw : List Reading} {time : Elapsed}

theorem read_iff (p : Program pin) (json : Bool) :
    read p json failure raw = some time ↔ ObservedTime failure raw time := by
  constructor
  · intro ok
    unfold read at ok
    split at ok
    · cases ok; constructor
    · simp only [origins_exact,Bind.bind,Option.bind_some,update_exact] at ok
      split at ok
      · rename_i check
        obtain ⟨rfl,rfl,ab,bc,cd⟩ := check
        split at ok
        · cases ok; constructor; exact ⟨ab,bc,cd,by assumption⟩
        · contradiction
      · contradiction
    · contradiction
  · intro ok
    cases ok with
    | malformed => rfl
    | unsupported _ _ h =>
      simp [read,origins_exact,update_exact,h.1,h.2.1,h.2.2.1]
      exact h.2.2.2

theorem ObservedTime.erase (obs : ObservedTime failure raw time) :
    Delivery.Timing failure (raw.map Reading.event) time := by
  cases obs with
  | malformed => constructor
  | unsupported _ _ ok => constructor; exact ok

theorem complete_trace (p : Program pin) (json : Bool) (h : read p json failure raw = some time)
    {rest : List Reading} (long : rest ≠ []) : read p json failure (raw ++ rest) = none := by
  have exactTime := Delivery.read_time_iff.mpr ((read_iff p json).mp h).erase
  have no := Delivery.no_unread_suffix exactTime (rest := rest.map Reading.event) (by simpa)
  cases extra : read p json failure (raw ++ rest) with
  | none => rfl
  | some =>
    have erased := Delivery.read_time_iff.mpr ((read_iff p json).mp extra).erase
    rw [List.map_append,no] at erased
    contradiction

theorem determined {other : Elapsed} (a b : List Reading) (ha : ObservedTime failure a time)
    (hb : ObservedTime failure b other) (eq : a.map Reading.event = b.map Reading.event) :
    a = b := by
  cases ha <;> cases hb <;> simp [Reading.event] at eq ⊢ <;> grind

/-! The no-expansion path accepts a command with literal separator or
plain operands. The probe and foreign-parser contract refer to the actual
argv, including argument order. No delimiter is injected before probing. -/

def bare : List String → Option (List String × Request)
  | b :: a :: "includes" :: flags => some (flags.reverse,.pair .inclusion a b)
  | b :: a :: "overlap" :: flags => some (flags.reverse,.pair .overlap a b)
  | b :: a :: "equivalent" :: flags => some (flags.reverse,.pair .equivalence a b)
  | t :: "empty" :: flags => some (flags.reverse,.empty t)
  | _ => none

def operands (args : List String) : Option (List String × Request) :=
  match Startup.split args.reverse with
  | some pair => some pair
  | none => bare args.reverse

theorem operands_exact {argv xs : List String} {x : Request}
    (ok : operands argv = some (xs,x)) :
    argv = xs ++ Startup.suffix x ∨ argv = xs ++ Dispatch.tokens x := by
  unfold operands at ok
  split at ok
  · cases ok
    left
    rename_i h
    simpa using Entry.split_recovers h
  · right
    have tail : ∀ ys, bare ys = some (xs,x) → ys.reverse = xs ++ Dispatch.tokens x := by
      intro ys read
      unfold bare at read
      split at read <;> first | contradiction | (cases read; simp [Dispatch.tokens])
    simpa using tail _ ok

def recognize (argv : List String) : Option Startup.Parsed := do
  let (exe :: xs,x) ← operands argv | none
  let sorted ← Flags.normalize xs
  let o ← Argv.Syntax.readFlags (exe :: sorted)
  return ⟨o,x⟩

theorem recover {argv : List String} {fields : Startup.Parsed}
    (h : recognize argv = some fields) :
    ∃ exe xs ys, (argv = (exe :: xs) ++ Startup.suffix fields.request ∨
      argv = (exe :: xs) ++ Dispatch.tokens fields.request) ∧ xs.Perm ys ∧
      Argv.Syntax.readFlags (exe :: ys) = some fields.options ∧
      Startup.recognize ((exe :: ys) ++ Startup.suffix fields.request) = some fields := by
  obtain ⟨⟨flags,x⟩,splitArgs,rest⟩ := Option.bind_eq_some_iff.mp h
  cases flags with
  | nil => contradiction
  | cons exe xs =>
    obtain ⟨ys,norm,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨o,read,result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    obtain ⟨_,_,_,_,_,_,_,_,_,perm⟩ := Flags.normalization_sound norm
    exact ⟨exe,xs,ys,operands_exact splitArgs,perm,read,Startup.syntax_read _ _ _ read⟩

def arguments (p : Program pin) (svc : Startup.Services) (argv : List String) :
    Option Startup.Parsed := do
  if !Entry.native argv then none else
    let copied ← Entry.copyArgs p.cmd.entry.args argv
    if Entry.original p.cmd.entry.args svc copied then recognize copied else none

structure Ordinary (svc : Startup.Services) (argv : List String) (fields : Startup.Parsed) : Prop where
  native : Argv.Native argv
  plain : Argv.Plain argv
  probe : ∀ path, Argv.pathToProbe argv = some path → svc.isFile path = false
  recognized : recognize argv = some fields

theorem arguments_iff (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fields : Startup.Parsed) :
    arguments p svc argv = some fields ↔ Ordinary svc argv fields := by
  by_cases h : Entry.native argv = true
  · have yes := (Entry.native_iff argv).mp h
    simp only [arguments,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Bind.bind,Option.bind_eq_some_iff,Entry.copy_exact p.cmd.loaded]
    constructor
    · rintro ⟨_,⟨plain,rfl⟩,rest⟩
      split at rest
      · exact ⟨yes,plain,(Entry.original_exact p.cmd.loaded svc _).mp (by assumption),rest⟩
      · contradiction
    · rintro ⟨_,plain,probe,fields⟩
      exact ⟨argv,⟨plain,rfl⟩,by rw [ite_eq_left
        ((Entry.original_exact p.cmd.loaded svc argv).mpr probe)]; exact fields⟩
  · constructor
    · simp [arguments,Bool.eq_false_iff.mpr h]
    · intro ok; exact (h ((Entry.native_iff _).mpr ok.native)).elim

open MatchRelG3CliEndpoint (defaultSelection defaultRule)
open MatchRelG3ConfigFile (Services)

variable {I S : Type} {svc : Startup.Services} {argv : List String}
    {fs : Services I S} {l : Entry.Launch}

def launch (p : Program pin) (svc : Startup.Services) (argv : List String) (fs : Services I S) :
    Option Entry.Launch := do
  let fields ← arguments p svc argv
  let cfg ← Entry.resolve p.cmd.entry fs fields.options
  let ci ← Entry.select p.cmd.entry cfg fields
  if wide fields.request then return ⟨fields,cfg,ci⟩ else none

structure Ready (svc : Startup.Services) (argv : List String) (fs : Services I S)
    (l : Entry.Launch) : Prop where
  ordinary : Ordinary svc argv l.fields
  writes : Entry.Effective l.cfg fs l.fields.options
  silent : l.fields.options.printConfig = false
  backend : l.fields.options.selection = defaultSelection
  ascii : l.cfg.alphabet = .ascii
  configured : MatchCLI.configure (l.fields.options.rule.getD defaultRule)
        l.cfg.ciExit.toInt = some l.ci
  width : Observed.InRange l.fields.request

theorem launch_iff (p : Program pin) :
    launch p svc argv fs = some l ↔ Ready svc argv fs l := by
  unfold launch
  constructor
  · intro ok
    obtain ⟨fields,r,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cfg,v,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ci,d,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
      obtain ⟨a,b,c,e⟩ := (Entry.select_iff p.cmd.loaded ..).mp d
      exact ⟨(arguments_iff p ..).mp r,(Entry.resolves p.cmd.loaded ..).mp v,a,b,c,e,
        (wide_iff _).mp (by assumption)⟩
    · contradiction
  · intro ready
    have selected := (Entry.select_iff p.cmd.loaded l.cfg l.fields l.ci).mpr
      ⟨ready.silent,ready.backend,ready.ascii,ready.configured⟩
    simp only [Bind.bind,Option.bind_some,(arguments_iff p ..).mpr ready.ordinary,
      (Entry.resolves p.cmd.loaded ..).mpr ready.writes,selected,(wide_iff _).mpr ready.width,
      ↓reduceIte]
    rfl

def Clap (svc : Startup.Services) (argv : List String) :=
  ∀ fields, recognize argv = some fields → svc.parseFrom argv = some fields

theorem Ready.start (ready : Ready svc argv fs l) (clap : Clap svc argv)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    Startup.start svc argv fs fmt = some (.ok (l.fields,l.cfg,ByteArray.empty)) := by
  have actual := clap _ ready.ordinary.recognized
  have same : Startup.decode svc argv = some l.fields := by
    simp only [Startup.decode,Argv.rewrite_plain ready.ordinary.plain]
    cases hp : Argv.pathToProbe argv with
    | none => exact actual
    | some path => simp [Option.any,ready.ordinary.probe path hp,actual]
  exact (Startup.start_exact same ready.silent).mpr ready.writes

theorem Ready.route (r : Ready svc argv fs l) : canonical.admitted l.cfg := by
  obtain ⟨_,_,_,valid⟩ := r.writes
  exact ⟨rfl,r.ascii,valid.2.1⟩

structure Plan where
  start : Entry.Launch
  failure : FrontendFailure
  elapsed : Elapsed

def Plan.options (q : Plan) : Options :=
  ⟨q.start.fields.options.json,q.start.fields.options.stats,q.start.ci,
    ⟨q.elapsed.parse,0,0,0,0⟩,q.elapsed.render⟩

def Plan.request (q : Plan) := q.start.fields.request

def plan (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (raw : List Reading) : Option Plan := do
  let l ← launch p svc argv fs
  let f ← parse p l.cfg l.fields.request
  let elapsed ← read p l.fields.options.json f raw
  return ⟨l,f,elapsed⟩

structure Reached (svc : Startup.Services) (argv : List String) (fs : Services I S)
    (raw : List Reading) (q : Plan) : Prop where
  ready : Ready svc argv fs q.start
  first : Diagnostics.FirstFailure q.start.cfg q.request q.failure
  clock : ObservedTime q.failure raw q.elapsed

variable {p : Program pin} {q : Plan} {io : Emit.Service} {result : Diagnostics.Result}

theorem plan_iff (p : Program pin) :
    plan p svc argv fs raw = some q ↔ Reached svc argv fs raw q := by
  unfold plan
  constructor
  · intro ok
    obtain ⟨l,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨failure,hf,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨elapsed,ht,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have ready := (launch_iff p).mp h
    exact ⟨ready,(parse_iff p _ _ _ ready.width).mp hf,(read_iff p _).mp ht⟩
  · intro reached
    rw [(launch_iff p).mpr reached.ready]
    simp only [Bind.bind,Option.bind_some,(parse_iff p _ _ _ reached.ready.width).mpr reached.first,
      (read_iff p q.start.fields.options.json).mpr reached.clock]
    rfl

theorem unique (p : Program pin) {other : Plan}
    (reached : Reached svc argv fs raw q) (reached' : Reached svc argv fs raw other) :
    q = other := Option.some.inj (((plan_iff p).mpr reached).symm.trans ((plan_iff p).mpr reached'))


/-- Follow the selected CLI branch on the unsupported report. The first
draft has rendering zero. JSON reads both saved totals, text uses the
reverse byte search, even on the no-statistics path. -/
def patch (p : Program pin) (cfg : NativeConfig) (x : Request) (o : Options)
    (side : Side) (e : FrontendError) : Option ByteArray := do
  let code := p.cmd.render
  let ph := Diagnostics.parsePhases o
  let full := MatchJSON.sum ph o.rendering
  let json ← RenderSites.flag o code.selector
  match code.choose.go json with
  | 88 =>
    RenderSites.jsonCall code.json (Diagnostics.unsupportedPrefix cfg x side e o)
      ('\n' :: MatchJSON.semantics.emit cfg.dot) 0 (MatchJSON.sum ph 0) o.rendering full
  | 109 =>
    let stats ← RenderSites.flag o code.text.flag
    let head := Diagnostics.unsupportedHeading side e
    let draft := if stats then (head ++ Diagnostics.unsupportedStats cfg) ++
        (MatchText.slot ++ ['\n']) else head
    let out ← RenderSites.finishText code.text draft ph o.rendering full
    return RenderSites.suffix code.text.lineFeed out
  | _ => none

theorem patch_exact (p : Program pin) (cfg : NativeConfig) (x : Request) (o : Options)
    (side : Side) (e : FrontendError) :
    patch p cfg x o side e = some (Diagnostics.unsupportedBytes cfg x side e o) := by
  have select : RenderSites.flag o RenderSites.canonical.selector = some o.json := rfl
  have flag : RenderSites.flag o RenderSites.canonical.text.flag = some o.stats := rfl
  simp only [patch,(RenderSites.decode_iff.mp p.cmd.text).2.1,select,Bind.bind,
    Option.bind_some,Diagnostics.unsupportedBytes]
  cases h : o.json with
  | false =>
    change ((RenderSites.flag o RenderSites.canonical.text.flag).bind _) = _
    rw [flag]
    simp only [Option.bind_some,RenderSites.text_finish]
    rfl
  | true =>
    change RenderSites.jsonCall RenderSites.canonical.json _ _ _ _ _ _ = _
    rw [RenderSites.json_call,ite_eq_left rfl,Diagnostics.unsupportedJSON,MatchJSON.line_end]
    simp only [MatchJSON.assembled,List.append_assoc,List.cons_append]

def send (p : Program pin) (cfg : NativeConfig) (x : Request) (o : Options) :
    FrontendFailure → Emit.Script
  | .input s e => Delivery.diagnostic p.cmd.delivery cfg x o (.input s e)
  | .unsupported s e =>
    .step .analyze fun _ =>
      match patch p cfg x o s e with
      | none => .unavailable
      | some frame => Delivery.returned p.cmd.delivery.code o .unsupported
          (UInt8.ofNat cfg.ciExit.toInt.toNat) frame

theorem send_exact (p : Program pin) (cfg : NativeConfig) (x : Request) (o : Options)
    (f : FrontendFailure) : send p cfg x o f = Delivery.diagnostic p.cmd.delivery cfg x o f := by
  cases f with
  | input => rfl
  | unsupported => simp only [send,patch_exact]; rfl

def Plan.script (q : Plan) (p : Program pin) : Emit.Script :=
  send p q.start.cfg q.request q.options q.failure

def Plan.produce (q : Plan) (io : Emit.Service) : Diagnostics.Result :=
  ⟨q.request,q.failure,Emit.play io
    (Diagnostics.publication q.start.cfg q.request q.options q.failure)⟩

theorem Plan.script_exact (q : Plan) (p : Program pin) (io : Emit.Service) :
    Emit.play io (q.script p) = (q.produce io).trace := by
  simp only [script,produce,send_exact,Delivery.diagnostic_exact]

def run (p : Program pin) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (io : Emit.Service) (raw : List Reading) : Option Diagnostics.Result := do
  let q ← plan p svc argv fs raw
  return ⟨q.request,q.failure,Emit.play io (q.script p)⟩

theorem run_iff (p : Program pin) :
    run p svc argv fs io raw = some result ↔
    ∃ q, Reached svc argv fs raw q ∧ result = q.produce io := by
  unfold run
  constructor
  · intro ok
    obtain ⟨q,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨q,(plan_iff p).mp h,by rw [Plan.script_exact]; rfl⟩
  · rintro ⟨q,h,rfl⟩
    rw [(plan_iff p).mpr h]
    simp only [Bind.bind,Option.bind_some,Plan.script_exact]
    rfl

theorem Reached.source (ok : Reached svc argv fs raw q) (p : Program pin) (io : Emit.Service) :
    let ctx := Entry.context pin io q.start ok.ready.route
    Pipeline.analyze ctx p.cmd.pipeline q.request = some (.frontend q.failure) ∧
    Diagnostics.process pin.mir canonical q.start.cfg ctx.first ctx.second ctx.clock
      (Dispatch.tokens q.request) q.options io = some (q.produce io) ∧
    Delivery.readTime q.failure (raw.map Reading.event) = some q.elapsed ∧
    MatchJSON.sum q.options.phases q.options.rendering < 2^128 ∧
    Delivery.seen (q.produce io).trace =
      Delivery.diagnosticResult q.start.cfg q.request q.options io q.failure := by
  let ctx := Entry.context pin io q.start ok.ready.route
  have early := (Delivery.early_iff p.cmd.delivery ctx p.cmd.pipeline q.request
    (raw.map Reading.event) q.failure (q.produce io).trace ok.ready.width).mpr
    ⟨ok.first,q.elapsed,ok.clock.erase,rfl⟩
  have timed := Delivery.read_time_iff.mpr ok.clock.erase
  refine ⟨(Delivery.early_sound _ _ _ _ _ _ _ ok.ready.width early).1,?_,timed,
    Delivery.total_fits timed ctx.options,?_⟩
  · exact Diagnostics.process_iff.mpr
      ⟨p.blocks,(gate_exact ..).mpr ⟨pin.checked,ok.ready.route⟩,rfl,ok.first,rfl⟩
  · rw [← Plan.script_exact q p]
    unfold Plan.script
    rw [send_exact]
    exact Delivery.diagnostic_seen ..

def Operand (cfg : NativeConfig) (pattern : String) : Request → Side → Prop
  | .empty s,.regex => s = pattern
  | .pair _ a _,.left => a = pattern
  | .pair _ a b,.right => b = pattern ∧ ∃ tree, Parse.run cfg a = .ok tree
  | _,_ => False

theorem Reached.operand (ok : Reached svc argv fs raw q) :
    ∃ side pattern e, q.failure = frontendFailure side e ∧ Parse.Rejected q.start.cfg pattern e ∧
      Operand q.start.cfg pattern q.request side := by
  have first := ok.first
  generalize q.request = req at first ⊢
  obtain ⟨s,t,e,h,r,x⟩ := Diagnostics.selected_error_fields first
  refine ⟨s,t,e,h,r,?_⟩
  cases req <;> cases s <;> exact x

/-- End-to-end ordinary branch. The analysis, clock and a single reached
write are determined before any assumption on the write receipt. -/
theorem run_sound (h : run p svc argv fs io raw = some result)
    (clap : Clap svc argv) (fmt : MatchRelG3CliEndpoint.Format I S) :
    ∃ q, Reached svc argv fs raw q ∧ result = q.produce io ∧
      Startup.start svc argv fs fmt = some (.ok (q.start.fields,q.start.cfg,ByteArray.empty)) ∧
      Diagnostics.process pin.mir canonical q.start.cfg ⟨0,0,0⟩ ⟨0,0,0⟩ (fun _ => 0)
        (Dispatch.tokens q.request) q.options io = some result ∧
      Delivery.seen result.trace =
        Delivery.diagnosticResult q.start.cfg q.request q.options io q.failure := by
  obtain ⟨q,ok,rfl⟩ := (run_iff p).mp h
  obtain ⟨_,proc,_,_,commit⟩ := ok.source p io
  exact ⟨q,ok,rfl,ok.ready.start clap fmt,proc,commit⟩

/-- Outcome of the one reached write. The site separates text, JSON and
stderr. Committed prefixes are observable even on a nonreturning write. -/
structure Write where
  stdout : Bool
  site : Emit.Site
  code : UInt8
  frame : ByteArray

def Write.seen (w : Write) (io : Emit.Service) :=
  Delivery.commit w.stdout w.code w.frame (io w.site w.frame)

def Plan.write (q : Plan) : Write :=
  match q.failure with
  | .input _ e => ⟨false,.diagnostic,2,Diagnostics.malformedBytes e⟩
  | .unsupported s e => ⟨true,Emit.body q.options.json,
      Diagnostics.unsupportedCode q.start.cfg q.options,
      Diagnostics.unsupportedBytes q.start.cfg q.request s e q.options⟩

theorem write_seen (q : Plan) (io : Emit.Service) :
    q.write.seen io = Delivery.diagnosticResult q.start.cfg q.request q.options io q.failure := by
  unfold Plan.write
  cases q.failure <;> rfl

theorem write_iff (h : run p svc argv fs io raw = some result)
    (ok : Reached svc argv fs raw q) (reported : Delivery.Seen) :
    Delivery.seen result.trace = reported ↔ q.write.seen io = reported := by
  obtain ⟨r,hr,rfl⟩ := (run_iff p).mp h
  obtain rfl := unique p ok hr
  rw [(ok.source p io).2.2.2.2,write_seen]

theorem Write.returned (w : Write) (io : Emit.Service) :
    (w.seen io).process = some ⟨w.code,if w.stdout then w.frame else ByteArray.empty,
        if w.stdout then ByteArray.empty else w.frame⟩ ↔
      (io w.site w.frame).fault = none ∧
      Delivery.count w.frame.size (io w.site w.frame) = w.frame.size := by
  rw [seen,Delivery.commit_process,← Delivery.full_iff_count]
  cases w with
  | mk stdout site code frame =>
    cases stdout <;> cases h : io site frame <;> simp [Emit.Receipt.fault]

theorem Write.receipts (w : Write) (a b : Emit.Service) :
    w.seen a = w.seen b ↔
      Delivery.count w.frame.size (a w.site w.frame) =
        Delivery.count w.frame.size (b w.site w.frame) ∧
      (a w.site w.frame).fault = (b w.site w.frame).fault := Delivery.commit_iff ..

def verify (p : Program pin) (svc : Startup.Services) (argv : List String) (fs : Services I S)
    (io : Emit.Service) (raw : List Reading) (reported : Delivery.Seen) : Bool :=
  match run p svc argv fs io raw with
  | none => false
  | some r => decide (Delivery.seen r.trace = reported)

theorem verify_iff (p : Program pin) (reported : Delivery.Seen) :
    verify p svc argv fs io raw reported = true ↔
      ∃ q, Reached svc argv fs raw q ∧ q.write.seen io = reported := by
  unfold verify
  cases h : run p svc argv fs io raw with
  | none =>
    constructor
    · intro no; contradiction
    · rintro ⟨q,ok,_⟩
      have executed := (run_iff (io := io) (result := q.produce io) p).mpr ⟨q,ok,rfl⟩
      rw [h] at executed
      contradiction
  | some r =>
    simp only [decide_eq_true_eq]
    constructor
    · intro sent
      obtain ⟨q,ok,_⟩ := (run_iff p).mp h
      exact ⟨q,ok,(write_iff h ok _).mp sent⟩
    · rintro ⟨q,ok,seen⟩
      exact (write_iff h ok _).mpr seen

def noFile (svc : Startup.Services) (argv : List String) :=
  (Argv.pathToProbe (Argv.rewrite argv)).any svc.isFile = false

theorem Ordinary.no_probe {fields : Startup.Parsed} (ok : Ordinary svc argv fields) :
    noFile svc argv := by
  rw [noFile,Argv.rewrite_plain ok.plain]
  cases h : Argv.pathToProbe argv with
  | none => rfl
  | some file => simp [Option.any,ok.probe file h]

/-- The dispatch is the continuation of this startup on precisely the
observed argv. No invented header or additional service write occurs. -/
theorem run_launch (h : run p svc argv fs io raw = some result)
    (clap : Clap svc argv) (fmt : MatchRelG3CliEndpoint.Format I S)
    (expand : Delivery.Expand) (ordinary : expand (Argv.rewrite argv) = .ok none) :
    ∃ q, Reached svc argv fs raw q ∧ result = q.produce io ∧
      Emit.play io (Delivery.launch p.cmd.delivery expand svc argv fs fmt
        (fun fields cfg => send p cfg fields.request q.options q.failure)) = result.trace := by
  obtain ⟨q,ok,rfl⟩ := (run_iff p).mp h
  refine ⟨q,ok,rfl,?_⟩
  rw [Delivery.launch_ordinary _ _ _ _ _ _ _ ordinary ok.ready.ordinary.no_probe,
    ok.ready.start clap fmt]
  simp only [Delivery.withHeader,ok.ready.silent,Bool.false_eq_true,↓reduceIte]
  exact Plan.script_exact q p io

/-- Startup rejection occurs before reading a parser origin. A successfully
started process is never classified as a startup rejection here. -/
def startupFailure (p : Program pin) (expand : Delivery.Expand) (svc : Startup.Services)
    (argv : List String) (fs : Services I S) (fmt : MatchRelG3CliEndpoint.Format I S)
    (io : Emit.Service) (raw : List Reading) : Option Delivery.Seen := do
  guard raw.isEmpty
  match expand (Argv.rewrite argv) with
  | .error msg => return Delivery.seen (Emit.play io (Delivery.fileError p.cmd.delivery msg))
  | .ok replacement =>
    let fields ← svc.parseFrom (replacement.getD (Argv.rewrite argv))
    let .error reject := Delivery.startup p.cmd.delivery fields.options fs fmt | none
    return Delivery.seen (Emit.play io reject)

theorem startup_no_events (expand : Delivery.Expand) (fmt : MatchRelG3CliEndpoint.Format I S)
    {seen : Delivery.Seen} (ok : startupFailure p expand svc argv fs fmt io raw = some seen) :
    raw = [] := by
  cases raw with
  | nil => rfl
  | cons => simp [startupFailure,guard] at ok

theorem startup_refines (expand : Delivery.Expand) (fmt : MatchRelG3CliEndpoint.Format I S)
    {seen : Delivery.Seen} (ok : startupFailure p expand svc argv fs fmt io raw = some seen)
    (next : Delivery.Continue) :
    Delivery.seen (Emit.play io (Delivery.launch p.cmd.delivery expand svc argv fs fmt next)) =
      seen := by
  obtain rfl := startup_no_events _ _ ok
  cases exp : expand (Argv.rewrite argv) with
  | error msg =>
    simp [startupFailure,guard,exp] at ok
    simp [Delivery.launch,exp,ok]
  | ok replacement =>
    cases parsed : svc.parseFrom (replacement.getD (Argv.rewrite argv)) with
    | none => simp [startupFailure,guard,exp,parsed] at ok
    | some fields =>
      cases h : Delivery.startup p.cmd.delivery fields.options fs fmt with
      | ok => simp [startupFailure,guard,exp,parsed,h] at ok
      | error =>
        simp [startupFailure,guard,exp,parsed,h] at ok
        simp [Delivery.launch,exp,parsed,h,ok]

theorem startup_disjoint (expand : Delivery.Expand) (fmt : MatchRelG3CliEndpoint.Format I S)
    {seen : Delivery.Seen} (early : startupFailure p expand svc argv fs fmt io raw = some seen) :
    run p svc argv fs io raw = none := by
  obtain rfl := startup_no_events _ _ early
  cases h : run p svc argv fs io [] with
  | none => rfl
  | some r =>
    obtain ⟨q,ok,_⟩ := (run_iff p).mp h
    have impossible : ∀ f t, ObservedTime f [] t → False := by intro f t bad; cases bad
    exact (impossible _ _ ok.clock).elim

end RegexRel.SourceRelation.Checked.FailureTrace
