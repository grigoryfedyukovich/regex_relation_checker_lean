module

public import RegexRel.SourceRelation.Checked.GuardedProcess
public import RegexRel.SourceRelation.Checked.FailureTrace

/-! A validated relation invocation with the configuration print gate open.
The serializer and first print run before the relation continuation. A
returned short write keeps its prefix and continues. An abort at the first
write leaves no report, clock consumption, or evidence file. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.HeaderRoute

open SourceMatch RelationEvidence
open SourceDelivery (evidence)
open RouteEnvelope (Draft env)
open Resource.LiveStorage (Policy)
open MatchRelG3CliEndpoint (Format defaultSelection defaultRule)
open MatchRelG3RawNfa (NativeConfig)

/-- Borrow positions and their declared TOML keys, in serializer order.
The alphabet borrow uses the qualified type in the local and the unqualified
type in the generic call. -/
def serializationFields : List (String × String × String) := [
  ("alphabet","config::Alphabet","Alphabet"),
  ("max_product_states","usize","usize"),
  ("timeout_ms","u64","u64"),
  ("max_repeat","usize","usize"),
  ("dot_matches_newline","bool","bool"),
  ("ci_exit_code","i32","i32")]

def fieldCall (i : Nat) (field : String × String × String) : Pin.Block :=
  let (key,borrowed,parameter) := field
  let pc := 10 + 4 * i
  let recv := 24 + 6 * i
  let lead := if i = 0 then
    "        _21 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);\n" ++
    "        _3 = move _21;\n"
  else ""
  ⟨pc,lead ++ s!"        _{recv} = &mut _3;\n" ++
    s!"        _{recv + 1} = &((*_1).{i}: {borrowed});\n" ++
    s!"        _{recv - 1} = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<{parameter}>(copy _{recv}, const \"{key}\", copy _{recv + 1}) -> [return: bb{pc + 2}, unwind unreachable];\n"⟩

def fieldTry (i : Nat) : Pin.Block :=
  let pc := 12 + 4 * i
  let control := 22 + 6 * i
  ⟨pc,s!"        _{control} = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _{control + 1}) -> [return: bb{pc + 1}, unwind unreachable];\n"⟩

def fieldBranch (i : Nat) : Pin.Block :=
  let pc := 13 + 4 * i
  let control := 22 + 6 * i
  ⟨pc,s!"        _{control + 4} = discriminant(_{control});\n" ++
    s!"        switchInt(move _{control + 4}) -> [0: bb{pc + 1}, 1: bb{pc + 2}, otherwise: bb9];\n"⟩

def configSerializer : Pin.Body :=
  ⟨35225,"fn config::_::<impl at src/config.rs:38:37: 38:46>::serialize(_1: &Config, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {",
    [⟨6,r###"        _6 = move (_18.0: usize);
        _5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Config", move _6) -> [return: bb7, unwind unreachable];
"###⟩,
     ⟨7,r###"        _4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb8, unwind unreachable];
"###⟩,
     ⟨8,r###"        _19 = discriminant(_4);
        switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb9];
"###⟩,
     ⟨34,r###"        _58 = move _3;
        _0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _58) -> [return: bb37, unwind unreachable];
"###⟩] ++
    serializationFields.zipIdx.map (fun (field,i) => fieldCall i field) ++
    (List.range serializationFields.length).flatMap (fun i => [fieldTry i,fieldBranch i])⟩

def alphabetSerializer : Pin.Body :=
  ⟨33070,"fn config::_::<impl at src/config.rs:7:67: 7:76>::serialize(_1: &Alphabet, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {",[
    ⟨0,r###"        _3 = discriminant((*_1));
        switchInt(move _3) -> [0: bb3, 1: bb2, otherwise: bb1];
"###⟩,
    ⟨2,r###"        _0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 1_u32, const "unicode") -> [return: bb4, unwind unreachable];
"###⟩,
    ⟨3,r###"        _0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Alphabet", const 0_u32, const "ascii") -> [return: bb4, unwind unreachable];
"###⟩]⟩

def serializers (mir : String) : Bool :=
  let rows := Artifact.rows mir
  configSerializer.check rows && alphabetSerializer.check rows

theorem serializer_bound {mir : String} (bound : serializers mir = true)
    {body : Pin.Body} (same : body = configSerializer ∨ body = alphabetSerializer)
    {block : Pin.Block} (present : block ∈ body.blocks) :
    ∃ captured, body.select (Artifact.rows mir) = some captured ∧
      block.select (Artifact.rows captured) = some block.body := by
  simp only [serializers,Bool.and_eq_true] at bound
  rcases same with rfl | rfl
  · exact Pin.checked_block bound.1 present
  · exact Pin.checked_block bound.2 present

structure Launch where
  route : SourceDelivery.Launch
  header : ByteArray

def select (entry : Entry.Program) (fields : Startup.Parsed) (cfg : NativeConfig) :
    Option MatchCLI.CI :=
  if Entry.dispatch entry.sites fields.request && decide (fields.options.selection = defaultSelection)
      && decide (cfg.alphabet = .ascii) then
    MatchCLI.configure (fields.options.rule.getD defaultRule) cfg.ciExit.toInt
  else none

theorem select_iff {entry : Entry.Program} {cli : String} (loaded : Entry.decode cli = some entry)
    (fields : Startup.Parsed) (cfg : NativeConfig) (ci : MatchCLI.CI) :
    select entry fields cfg = some ci ↔
      fields.options.selection = defaultSelection ∧ cfg.alphabet = .ascii ∧
        MatchCLI.configure (fields.options.rule.getD defaultRule) cfg.ciExit.toInt = some ci := by
  simp only [select,Entry.dispatch_exact loaded,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i same
    simp only [same.1,same.2,true_and]
  · rename_i bad
    exact ⟨fun h => (nomatch h),fun h => (bad ⟨h.1,h.2.1⟩).elim⟩

/-- Deserialize, apply all the options and validate before serializing.
The late command guard is reached only after the display branch. -/
def start {pin : Canonical.Capture} (pg : CommandTrace.Program pin) (svc : Startup.Services)
    (argv : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Option (Except MatchCLI.Process Launch) :=
  if serializers pin.mir then do
    let fields ← Entry.read pg.entry.args svc argv
    if fields.options.printConfig then
      match Config.startup (Startup.configInput fields.options) fs fmt with
      | .error refusal => some (.error refusal)
      | .ok (cfg,header) =>
        let ci ← select pg.entry fields cfg
        if h : cfg.alphabet = .ascii ∧ 0 < cfg.cap.toNat then
          some (.ok ⟨⟨⟨fields,cfg,ci⟩,⟨rfl,h⟩⟩,header⟩)
        else none
    else none
  else none

variable {pin : Canonical.Capture} {image : CommandTrace.Program pin}
    {pg : GuardedProcess.Program pin} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
    {l : Launch} {refusal : MatchCLI.Process}

theorem start_iff :
    start image svc argv fs fmt = some (.ok l) ↔
      serializers pin.mir = true ∧
      Entry.read image.entry.args svc argv = some l.route.val.fields ∧
      l.route.val.fields.options.printConfig = true ∧
      Config.startup (Startup.configInput l.route.val.fields.options) fs fmt =
        .ok (l.route.val.cfg,l.header) ∧
      select image.entry l.route.val.fields l.route.val.cfg = some l.route.val.ci := by
  by_cases bound : serializers pin.mir = true
  · simp only [start,bound,true_and,↓reduceIte,Bind.bind]
    constructor
    · intro ok
      obtain ⟨fields,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      by_cases printed : fields.options.printConfig = true
      · simp only [printed,↓reduceIte] at ok
        cases started : Config.startup (Startup.configInput fields.options) fs fmt with
        | error _ =>
          rw [started] at ok
          cases Option.some.inj ok
        | ok value =>
          obtain ⟨cfg,header⟩ := value
          rw [started] at ok
          obtain ⟨ci,selection,last⟩ := Option.bind_eq_some_iff.mp ok
          split at last
          · cases last
            exact ⟨read,printed,started,selection⟩
          · contradiction
      · simp [printed] at ok
    · rintro ⟨read,printed,started,selection⟩
      rcases l with ⟨⟨⟨fields,cfg,ci⟩,domain⟩,header⟩
      dsimp only at read printed started selection domain ⊢
      simp only [read,Option.bind_some,printed,↓reduceIte,started,selection,dite_eq_left domain.2]
  · simp [start,bound]

theorem refusal_iff :
    start image svc argv fs fmt = some (.error refusal) ↔
      serializers pin.mir = true ∧ ∃ fields, Entry.read image.entry.args svc argv = some fields ∧
        fields.options.printConfig = true ∧
        Config.startup (Startup.configInput fields.options) fs fmt = .error refusal := by
  by_cases bound : serializers pin.mir = true
  · simp only [start,bound,true_and,↓reduceIte,Bind.bind]
    constructor
    · intro ok
      obtain ⟨fields,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      by_cases printed : fields.options.printConfig = true
      · simp only [printed,↓reduceIte] at ok
        cases started : Config.startup (Startup.configInput fields.options) fs fmt with
        | error _ =>
          rw [started] at ok
          cases ok
          exact ⟨fields,read,printed,started⟩
        | ok value =>
          obtain ⟨cfg,header⟩ := value
          rw [started] at ok
          obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ok
          split at last
          · cases Option.some.inj last
          · cases last
      · simp [printed] at ok
    · rintro ⟨fields,read,printed,bad⟩
      simp only [read,Option.bind_some,printed,↓reduceIte,bad]
  · simp [start,bound]

abbrev Clap (svc : Startup.Services) (argv : List String) :=
  ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields

theorem decoded {fields : Startup.Parsed} (clap : Clap svc argv)
    (read : Entry.read image.entry.args svc argv = some fields) :
    Startup.decode svc argv = some fields :=
  let ⟨sizes,plain,files,recognized⟩ := (Entry.read_iff image.loaded svc argv fields).mp read
  Flags.decoded ⟨sizes,plain,files,clap⟩ recognized

theorem startup_source (clap : Clap svc argv) (ok : start image svc argv fs fmt = some (.ok l)) :
    Startup.start svc argv fs fmt = some (.ok (l.route.val.fields,l.route.val.cfg,l.header)) ∧
      Entry.Effective l.route.val.cfg fs l.route.val.fields.options ∧
      Startup.Settings (env pin l.route).options l.route.val.fields.options l.route.val.cfg ∧
      MatchConfig.Printable l.route.val.cfg.values ∧
      l.header = MatchCLI.utf (MatchConfig.header l.route.val.cfg.values) := by
  obtain ⟨_,read,flag,started,selected⟩ := start_iff.mp ok
  obtain ⟨values,display⟩ := (Config.startup_iff ..).mp started
  obtain ⟨backend,ascii,ci⟩ := (select_iff image.loaded ..).mp selected
  refine ⟨?_,values,⟨backend,ascii,rfl,rfl,ci⟩,?_⟩
  · simp only [Startup.start,decoded clap read,Bind.bind,Option.bind_some,started]; rfl
  · rw [MatchRelG3Config.executableDisplay,show
        (Startup.configInput l.route.val.fields.options).options.printConfig = true from flag,
        ite_eq_left (show true = true by rfl)] at display
    split at display
    · exact ⟨by assumption,(Except.ok.inj display).symm⟩
    · contradiction

theorem serializing_failure {fields : Startup.Parsed} {v : RegexConfig.Config}
    (bound : serializers pin.mir = true) (read : Entry.read image.entry.args svc argv = some fields) (flag : fields.options.printConfig = true)
    (resolved : Config.resolved (Startup.configInput fields.options) fs = .ok v)
    (bad : ¬ MatchConfig.Printable v) :
    start image svc argv fs fmt = some (.error ⟨3,ByteArray.empty,
      "internal error while rendering configuration: out-of-range value for u64 type\n".toUTF8⟩) := by
  apply refusal_iff.mpr
  refine ⟨bound,fields,read,flag,?_⟩
  rw [Config.startup,resolved]
  simp only [MatchRelG3Config.executableDisplay,show
    (Startup.configInput fields.options).options.printConfig = true from flag,
    ↓reduceIte,ite_eq_right bad]; rfl

theorem refused_source (clap : Clap svc argv) (bad : start image svc argv fs fmt = some (.error refusal)) :
    Startup.start svc argv fs fmt = some (.error refusal) ∧ refusal.out = ByteArray.empty ∧
      (refusal.code = 2 ∨ refusal.code = 3) := by
  obtain ⟨_,fields,read,_,error⟩ := refusal_iff.mp bad
  obtain ⟨empty,code,_⟩ := Delivery.startup_error image.delivery fields.options fs fmt Emit.good refusal error
  refine ⟨?_,empty,code⟩
  simp only [Startup.start,decoded clap read,Bind.bind,Option.bind_some,error]; rfl

structure Result where
  file : Option ByteArray
  trace : Emit.Trace

def refused (io : Emit.Service) (p : MatchCLI.Process) : Result :=
  ⟨none,Emit.play io (Emit.reject p.code p.err)⟩

def interrupted (io : Emit.Service) (l : Launch) (f : Emit.Fault) : Result :=
  ⟨none,⟨[(.write .header l.header,io .header l.header)],.abort f⟩⟩

def continued (io : Emit.Service) (l : Launch) (pk : CommandTrace.Packet) : Result :=
  ⟨some pk.file,Emit.Trace.push (.write .header l.header) (io .header l.header) pk.result.trace⟩

/-- A report continuation is supplied lazily. Both early exits bypass all
graph, clock, formatter, and evidence processing in that continuation. -/
def finish (io : Emit.Service) (started : Option (Except MatchCLI.Process Launch))
    (next : Launch → Option CommandTrace.Packet) : Option Result := do
  let launch ← started
  match launch with
  | .error refusal => some (refused io refusal)
  | .ok l =>
    match (io .header l.header).fault with
    | some fault => some (interrupted io l fault)
    | none => (next l).map (continued io l)

def draft {pin : Canonical.Capture} (pg : GuardedProcess.Program pin) (p : Policy)
    (limits : Schema.Limits) (l : Launch) (raw : List ClockSites.Reading) : Option Draft :=
  RouteEnvelope.produce (env pin l.route) pg.image p (evidence (PinDelta.authority limits) l.route.val) raw

def readDraft {pin : Canonical.Capture} (pg : GuardedProcess.Program pin) (p : Policy)
    (limits : Schema.Limits) (l : Launch) (raw : List ClockSites.Reading) (file : ByteArray) : Option Draft :=
  RouteEnvelope.inspect (env pin l.route) pg.image p (evidence (PinDelta.authority limits) l.route.val) raw file

theorem read_draft_iff {p : Policy} {limits : Schema.Limits} {raw : List ClockSites.Reading}
    {file : ByteArray} {d : Draft} :
    readDraft pg p limits l raw file = some d ↔ draft pg p limits l raw = some d ∧ file = d.file :=
  RouteEnvelope.inspect_iff rfl

theorem draft_valid {p : Policy} {limits : Schema.Limits} {raw : List ClockSites.Reading}
    {d : Draft} (ready : draft pg p limits l raw = some d) :
    raw = ClockSites.readings d.clock ∧ d.clock.valid = true ∧ MatchJSON.Fits128 d.clock.phases d.clock.rendering := by
  obtain ⟨pk,run,rfl⟩ := RouteEnvelope.produce_iff.mp ready
  exact CommandTrace.clock_exact run

def run (pg : GuardedProcess.Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) : Option Result :=
  finish io (start pg.image svc argv fs fmt) fun l => do
    let d ← draft pg p limits l raw
    GuardedProcess.issue pg l.route d io

/-- Use the original timing substitution and its original evidence binding. -/
def original (image : CommandTrace.Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading) : Option Result :=
  finish io (start image svc argv fs fmt) fun l =>
    CommandTrace.run (SourceDelivery.base pin io l.route) image p
      (evidence ⟨1,PinDelta.previous,limits⟩ l.route.val) raw

def read (pg : GuardedProcess.Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : Option ByteArray) : Option Result := do
  let result ← finish io (start pg.image svc argv fs fmt) fun l => do
    let bytes ← file
    let d ← readDraft pg p limits l raw bytes
    GuardedProcess.issue pg l.route d io
  if file = result.file then some result else none

def check (pg : GuardedProcess.Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : Option ByteArray) (claim : Delivery.Seen) : Bool :=
  (read pg p limits svc argv fs fmt io raw file).any (fun r => decide (Delivery.seen r.trace = claim))

variable {p : Policy} {limits : Schema.Limits} {io : Emit.Service} {raw : List ClockSites.Reading}
    {file : Option ByteArray} {result : Result} {d : Draft}

theorem run_refused (bad : start pg.image svc argv fs fmt = some (.error refusal)) :
    run pg p limits svc argv fs fmt io raw = some (refused io refusal) := by
  simp only [run,finish,bad,Bind.bind,Option.bind_some]

theorem run_interrupted (started : start pg.image svc argv fs fmt = some (.ok l))
    {f : Emit.Fault} (bad : (io .header l.header).fault = some f) :
    run pg p limits svc argv fs fmt io raw = some (interrupted io l f) := by
  simp only [run,finish,started,Bind.bind,Option.bind_some,bad]

theorem run_continued (started : start pg.image svc argv fs fmt = some (.ok l))
    (ok : (io .header l.header).fault = none) :
    run pg p limits svc argv fs fmt io raw = some result ↔
      ∃ d, draft pg p limits l raw = some d ∧
        result = continued io l (GuardedProcess.packet pin l.route d io) := by
  simp only [run,finish,started,Bind.bind,Option.bind_some,ok]
  cases made : draft pg p limits l raw with
  | none => simp
  | some d =>
    simp [GuardedProcess.issue_exact pg l.route d io (draft_valid made).2.1,eq_comm]

theorem read_iff :
    read pg p limits svc argv fs fmt io raw file = some result ↔
      run pg p limits svc argv fs fmt io raw = some result ∧ file = result.file := by
  unfold read run
  cases launched : start pg.image svc argv fs fmt with
  | none => simp [finish]
  | some entry =>
    cases entry with
    | error refusal =>
      simp [finish]
      constructor
      · rintro ⟨wire,rfl⟩
        exact ⟨rfl,wire⟩
      · rintro ⟨rfl,wire⟩
        exact ⟨wire,rfl⟩
    | ok l =>
      cases receipt : (io .header l.header).fault with
      | some f =>
        simp [finish,receipt]
        constructor
        · rintro ⟨wire,rfl⟩
          exact ⟨rfl,wire⟩
        · rintro ⟨rfl,wire⟩
          exact ⟨wire,rfl⟩
      | none =>
        simp only [finish,Bind.bind,Option.bind_some,receipt]
        constructor
        · intro ok
          obtain ⟨actual,ready,last⟩ := Option.bind_eq_some_iff.mp ok
          split at last
          · rename_i same
            cases last
            obtain ⟨pk,issued,rfl⟩ := Option.map_eq_some_iff.mp ready
            obtain ⟨bytes,provided,issued⟩ := Option.bind_eq_some_iff.mp issued
            obtain ⟨d,read,issued⟩ := Option.bind_eq_some_iff.mp issued
            have made := (read_draft_iff.mp read).1
            rw [made,Option.bind_some,issued]
            exact ⟨rfl,same⟩
          · contradiction
        · rintro ⟨ran,rfile⟩
          obtain ⟨pk,issued,rfl⟩ := Option.map_eq_some_iff.mp ran
          obtain ⟨d,made,issued⟩ := Option.bind_eq_some_iff.mp issued
          rw [GuardedProcess.issue_exact pg l.route d io (draft_valid made).2.1] at issued
          cases issued
          have provided : file = some d.file := rfile
          have wire : readDraft pg p limits l raw d.file = some d :=
            read_draft_iff.mpr ⟨made,rfl⟩
          simp only [provided,Option.bind_some,wire,GuardedProcess.issue_exact pg l.route d io
            (draft_valid made).2.1,Option.map_some]
          exact ite_eq_left rfl

theorem check_iff {claim : Delivery.Seen} :
    check pg p limits svc argv fs fmt io raw file claim = true ↔
      ∃ result, run pg p limits svc argv fs fmt io raw = some result ∧
        file = result.file ∧ Delivery.seen result.trace = claim := by
  unfold check
  cases h : read pg p limits svc argv fs fmt io raw file with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨r,ran,wire,_⟩
      have valid := read_iff.mpr ⟨ran,wire⟩
      rw [h] at valid
      contradiction
  | some r =>
    obtain ⟨ran, wire⟩ := read_iff.mp h
    simp only [Option.any_some,decide_eq_true_eq]
    constructor
    · intro eq
      exact ⟨r,ran,wire,eq⟩
    · rintro ⟨other,again,_,eq⟩
      cases ran.symm.trans again
      exact eq


theorem checked_continuation (started : start pg.image svc argv fs fmt = some (.ok l))
    (returned : (io .header l.header).fault = none) {claim : Delivery.Seen} :
    check pg p limits svc argv fs fmt io raw file claim = true ↔
      ∃ d, draft pg p limits l raw = some d ∧ file = some d.file ∧
        Delivery.seen (continued io l (GuardedProcess.packet pin l.route d io)).trace = claim := by
  constructor
  · intro accepted
    obtain ⟨result,run,bytes,seen⟩ := check_iff.mp accepted
    obtain ⟨d,made,rfl⟩ := (run_continued started returned).mp run
    exact ⟨d,made,bytes,seen⟩
  · rintro ⟨d,made,bytes,seen⟩
    exact check_iff.mpr ⟨_,(run_continued started returned).mpr ⟨d,made,rfl⟩,bytes,seen⟩


theorem run_refusal_seen (bad : start pg.image svc argv fs fmt = some (.error refusal)) :
    ∃ result, run pg p limits svc argv fs fmt io raw = some result ∧ result.file = none ∧
      Delivery.seen result.trace =
        Delivery.commit false refusal.code refusal.err (io .diagnostic refusal.err) :=
  ⟨refused io refusal,run_refused bad,rfl,Delivery.rejection _ _ _⟩

theorem aborted_header (started : start pg.image svc argv fs fmt = some (.ok l))
    {f : Emit.Fault} {n : Nat} (bad : io .header l.header = .abort f n) :
    ∃ result, run pg p limits svc argv fs fmt io raw = some result ∧ result.file = none ∧
      result.trace.events = [(.write .header l.header,.abort f n)] ∧
      Delivery.seen result.trace = ⟨.abort f,l.header.extract 0 n,ByteArray.empty⟩ := by
  have stopped : (io .header l.header).fault = some f := by rw [bad]; rfl
  refine ⟨interrupted io l f,run_interrupted started stopped,rfl,?_,?_⟩
  · simp only [interrupted,bad]
  · simp only [interrupted,bad,Delivery.seen,Emit.stream,Emit.Site.channel,
      ↓reduceIte,Emit.Receipt.bytes,ByteArray.append_empty]; rfl

theorem continued_trace (pg : GuardedProcess.Program pin) (l : Launch) (d : Draft) (io : Emit.Service)
    (header : (io .header l.header).fault = none) :
    (continued io l (GuardedProcess.packet pin l.route d io)).trace =
      Emit.play io (Delivery.withHeader pg.image.delivery true l.header (fun _ =>
        GuardSites.script pg.render (GuardedProcess.config pin l.route d).options
          d.reply (GuardedProcess.render pin l.route d))) := by
  rw [Delivery.withHeader,ite_eq_left rfl,pg.image.delivery.checked]
  change _ = Emit.play io (.step (.write .header l.header) _)
  rw [Emit.step_return (a := .write .header l.header) header,GuardSites.script_exact pg.decoded]
  rfl

theorem two_writes (pg : GuardedProcess.Program pin) (l : Launch) (d : Draft) (io : Emit.Service)
    (header : (io .header l.header).fault = none) :
    let opts := (GuardedProcess.config pin l.route d).options
    let body := GuardedProcess.render pin l.route d
    let receipt := io (Emit.body opts.json) body
    let trace := (continued io l (GuardedProcess.packet pin l.route d io)).trace
    trace.events =
      [(.write .header l.header,io .header l.header),(.analyze,.delivered),
        (.render opts.json,.delivered),(.write (Emit.body opts.json) body,receipt)] ++
      (if receipt.fault.isNone then [(.policy opts.ci.rule (Publication.status d.reply.verdict),.delivered)]
       else []) ∧
    Delivery.seen trace = Delivery.prepend ((io .header l.header).bytes l.header)
      (Delivery.commit true (Publication.code opts d.reply) body receipt) := by
  let opts := (GuardedProcess.config pin l.route d).options
  let body := GuardedProcess.render pin l.route d
  have trace := continued_trace pg l d io header
  have delivery := Delivery.two_writes pg.image.delivery l.header opts d.reply body io header
  rw [Delivery.script_exact] at delivery
  refine ⟨?_,?_⟩
  · change (Emit.Trace.push (.write .header l.header) (io .header l.header)
      (Emit.play io (Publication.script opts d.reply body))).events = _
    dsimp only [opts,body]
    cases h : io (Emit.body (GuardedProcess.config pin l.route d).options.json)
        (GuardedProcess.render pin l.route d) <;>
      simp [Publication.script,Emit.play,Emit.response,Emit.Trace.push,h,Emit.Receipt.fault]
  · rw [trace,GuardSites.script_exact pg.decoded]
    exact delivery

theorem complete_receipts (pg : GuardedProcess.Program pin) (l : Launch) (d : Draft)
    (io : Emit.Service) (headerReturns : (io .header l.header).fault = none) :
    let opts := (GuardedProcess.config pin l.route d).options
    let body := GuardedProcess.render pin l.route d
    let bodyReceipt := io (Emit.body opts.json) body
    Emit.observe (continued io l (GuardedProcess.packet pin l.route d io)).trace =
      some ⟨Publication.code opts d.reply,l.header ++ body,ByteArray.empty⟩ ↔
      bodyReceipt.fault = none ∧ (io .header l.header).bytes l.header = l.header ∧
        bodyReceipt.bytes body = body := by
  let opts := (GuardedProcess.config pin l.route d).options
  let body := GuardedProcess.render pin l.route d
  let first := io .header l.header
  let second := io (Emit.body opts.json) body
  have joined := (two_writes pg l d io headerReturns).2
  rw [← Delivery.seen_process,joined]
  change (Delivery.prepend (first.bytes l.header)
    (Delivery.commit true (Publication.code opts d.reply) body second)).process =
    some ⟨Publication.code opts d.reply,l.header ++ body,ByteArray.empty⟩ ↔
      second.fault = none ∧ first.bytes l.header = l.header ∧ second.bytes body = body
  simp only [Delivery.prepend,Delivery.commit,Delivery.Seen.process,↓reduceIte]
  cases returned : second.fault with
  | some why => simp
  | none =>
    simp only [eq_self,true_and]
    constructor
    · intro delivered
      have bytes := congrArg MatchCLI.Process.out (Option.some.inj delivered)
      have count := congrArg ByteArray.size bytes
      rw [ByteArray.size_append,ByteArray.size_append,(Delivery.count_exact l.header first).1,
        (Delivery.count_exact body second).1] at count
      have firstLe : Delivery.count l.header.size first ≤ l.header.size := by
        cases first <;> simp [Delivery.count]
      have secondLe : Delivery.count body.size second ≤ body.size := by
        cases second <;> simp [Delivery.count]
      change Delivery.count l.header.size first + Delivery.count body.size second =
        l.header.size + body.size at count
      have firstFull : Delivery.count l.header.size first = l.header.size := by omega
      have secondFull : Delivery.count body.size second = body.size := by omega
      exact ⟨(Delivery.full_iff_count _ _).mpr firstFull,
        (Delivery.full_iff_count _ _).mpr secondFull⟩
    · rintro ⟨head,tail⟩
      rw [head,tail]

theorem continuation_source (clap : Clap svc argv)
    (started : start pg.image svc argv fs fmt = some (.ok l))
    (expand : Delivery.Expand)
    (ordinary : expand (Argv.rewrite argv) = .ok none)
    (next : Delivery.Continue) :
    Delivery.launch pg.image.delivery expand svc argv fs fmt next =
      Delivery.withHeader pg.image.delivery true l.header
        (fun _ => next l.route.val.fields l.route.val.cfg) := by
  obtain ⟨_,read,flag,_,_⟩ := start_iff.mp started
  obtain ⟨_,plain,ordinaryFile,_⟩ :=
    (Entry.read_iff pg.image.loaded svc argv l.route.val.fields).mp read
  have noFile : (Argv.pathToProbe (Argv.rewrite argv)).any svc.isFile = false := by
    rw [Argv.rewrite_plain plain]
    cases probe : Argv.pathToProbe argv with
    | none => rfl
    | some file => exact ordinaryFile file probe
  rw [Delivery.launch_ordinary _ _ _ _ _ _ _ ordinary noFile,(startup_source clap started).1]
  change Delivery.withHeader _ l.route.val.fields.options.printConfig l.header _ = _
  rw [flag]

theorem guarded_source (pg : GuardedProcess.Program pin) :
    pg.candidate.cli = GuardSites.transform pg.image.cli ∧
    pg.render.source = pg.image.render ∧
    Delivery.shape (Artifact.rows pg.image.cli) = true :=
  ⟨(GuardedProcess.linked pg).1,(GuardedProcess.linked pg).2.2.1,pg.image.delivery.fixedSites⟩


/-- Continue from a returned header into the first failed operand. The
short diagnostic clock stream is checked by the same located parser and
renderer used for the header-free early path. -/
def early (sites : FailureTrace.Program pin) (l : Launch) (raw : List ClockSites.Reading) :
    Option FailureTrace.Plan := do
  if !FailureTrace.wide l.route.val.fields.request then none else
    let failure ← FailureTrace.parse sites l.route.val.cfg l.route.val.fields.request
    let elapsed ← FailureTrace.read sites l.route.val.fields.options.json failure raw
    pure ⟨l.route.val,failure,elapsed⟩

def diagnostic (pg : GuardedProcess.Program pin) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) : Option Result := do
  let .ok launched ← start pg.image svc argv fs fmt | none
  if (io .header launched.header).fault.isSome then none else
    let sites ← FailureTrace.load pg.image
    let plan ← early sites launched raw
    pure ⟨none,Emit.play io (Delivery.withHeader pg.image.delivery true launched.header
      (fun _ => plan.script sites))⟩

theorem early_iff (sites : FailureTrace.Program pin) {q : FailureTrace.Plan} :
    early sites l raw = some q ↔
      q.start = l.route.val ∧ Observed.InRange q.request ∧
      Diagnostics.FirstFailure q.start.cfg q.request q.failure ∧
      FailureTrace.ObservedTime q.failure raw q.elapsed := by
  constructor
  · intro accepted
    unfold early at accepted
    split at accepted
    · contradiction
    · rename_i width
      have range := (FailureTrace.wide_iff _).mp (by simpa using width)
      obtain ⟨f,parsed,rest⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨t,read,last⟩ := Option.bind_eq_some_iff.mp rest
      cases last
      exact ⟨rfl,range,(FailureTrace.parse_iff sites _ _ _ range).mp parsed,
        (FailureTrace.read_iff sites _).mp read⟩
  · rintro ⟨same,width,first,read⟩
    cases q with
    | mk start failure elapsed =>
      change start = l.route.val at same
      subst start
      change Observed.InRange l.route.val.fields.request at width
      change Diagnostics.FirstFailure l.route.val.cfg l.route.val.fields.request failure at first
      change FailureTrace.ObservedTime failure raw elapsed at read
      simp only [early,(FailureTrace.wide_iff _).mpr width,Bool.not_true,Bool.false_eq_true,
        (FailureTrace.parse_iff sites _ _ _ width).mpr first,(FailureTrace.read_iff sites _).mpr read,
        ↓reduceIte,Bind.bind,Option.bind_some]; rfl

theorem diagnostic_iff :
    diagnostic pg svc argv fs fmt io raw = some result ↔
      ∃ (l : Launch) (sites : FailureTrace.Program pin) (q : FailureTrace.Plan),
        start pg.image svc argv fs fmt = some (.ok l) ∧
        (io .header l.header).fault = none ∧ FailureTrace.load pg.image = some sites ∧
        q.start = l.route.val ∧ Observed.InRange q.request ∧
        Diagnostics.FirstFailure q.start.cfg q.request q.failure ∧
        FailureTrace.ObservedTime q.failure raw q.elapsed ∧ result.file = none ∧
        Delivery.seen result.trace = Delivery.prepend ((io .header l.header).bytes l.header)
          (q.write.seen io) ∧
        result.trace = Emit.play io (Delivery.withHeader pg.image.delivery true l.header
          (fun _ => q.script sites)) := by
  constructor
  · intro h
    unfold diagnostic at h
    obtain ⟨start,ready,h⟩ := Option.bind_eq_some_iff.mp h
    cases start with
    | error err => contradiction
    | ok l =>
      change (if (io .header l.header).fault.isSome then none else do
        let sites ← FailureTrace.load pg.image
        let plan ← early sites l raw
        pure ⟨none,Emit.play io (Delivery.withHeader pg.image.delivery true l.header
          (fun _ => plan.script sites))⟩) = some result at h
      cases returned : (io .header l.header).fault with
      | some why => simp [returned] at h
      | none =>
        simp only [returned,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at h
        obtain ⟨sites,built,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨q,plan,last⟩ := Option.bind_eq_some_iff.mp h
        cases last
        obtain ⟨same,width,first,clock⟩ := (early_iff sites).mp plan
        refine ⟨l,sites,q,ready,returned,built,same,width,first,clock,rfl,?_,rfl⟩
        rw [Delivery.header_return _ _ _ _ returned,FailureTrace.Plan.script_exact,
          FailureTrace.write_seen]
        rw [FailureTrace.Plan.produce,← Delivery.diagnostic_exact sites.cmd.delivery]
        exact congrArg (Delivery.prepend ((io .header l.header).bytes l.header))
          (Delivery.diagnostic_seen sites.cmd.delivery q.start.cfg q.request q.options io q.failure)
  · rintro ⟨l,sites,q,ready,returned,built,same,width,first,clock,wire,_,trace⟩
    have plan := (early_iff sites).mpr ⟨same,width,first,clock⟩
    rw [diagnostic,ready]
    simp only [Bind.bind,Option.bind_some,returned,Option.isSome_none,Bool.false_eq_true,↓reduceIte,built,plan]
    cases result
    dsimp only at wire trace
    cases wire
    cases trace
    rfl

theorem diagnostic_excludes_draft (bad : diagnostic pg svc argv fs fmt io raw = some result)
    (started : start pg.image svc argv fs fmt = some (.ok l))
    (other : List ClockSites.Reading) :
    draft pg p limits l other = none := by
  obtain ⟨actual,_,q,launched,_,_,same,width,first,_,_,_,_⟩ := diagnostic_iff.mp bad
  have equal := Except.ok.inj (Option.some.inj (launched.symm.trans started))
  subst actual
  have inRange : Observed.InRange l.route.val.fields.request := by
    rw [FailureTrace.Plan.request,same] at width
    exact width
  have failed : Diagnostics.FirstFailure l.route.val.cfg l.route.val.fields.request q.failure := by
    rw [FailureTrace.Plan.request,same] at first
    exact first
  cases made : draft pg p limits l other with
  | none => rfl
  | some d =>
    obtain ⟨pk,ran,_⟩ := RouteEnvelope.produce_iff.mp made
    obtain ⟨_,_,produced⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨input,graph,_,planned,_,_,_,_⟩ := CommandTrace.produce_iff.mp produced
    let ctx := QualifiedProcess.allocate (env pin l.route) input
    have prepared : Trust.Frontend.checked pg.image.pipeline.base.frontend
        ctx.cfg ctx.first l.route.val.fields.request = some (input,graph) :=
      (QualifiedProcess.preflight_iff.mp (BudgetedOutput.ready planned)).1
    have rejected := (Delivery.first_iff ctx pg.image.pipeline _ _ inRange).mpr failed
    erw [Trust.ClassEscape.read_exact _ _ _ _ pg.image.pipeline.same] at rejected
    unfold Trust.Frontend.checked at prepared
    simp only [rejected,Bind.bind,Option.bind_some] at prepared
    contradiction

theorem diagnostic_rejects_file (bad : diagnostic pg svc argv fs fmt io raw = some result)
    (other : Emit.Service) (events : List ClockSites.Reading) (wire : ByteArray)
    (claim : Delivery.Seen) :
    check pg p limits svc argv fs fmt other events (some wire) claim = false := by
  obtain ⟨l,_,_,started,_,_,_,_,_,_,_,_,_⟩ := diagnostic_iff.mp bad
  by_cases ok : check pg p limits svc argv fs fmt other events (some wire) claim = true
  · obtain ⟨r,ran,file,_⟩ := check_iff.mp ok
    cases receipt : (other .header l.header).fault with
    | some f =>
      cases ran.symm.trans (run_interrupted started receipt)
      cases file
    | none =>
      obtain ⟨d,made,_⟩ := (run_continued started receipt).mp ran
      rw [diagnostic_excludes_draft (p := p) (limits := limits) bad started events] at made
      contradiction
  · exact Bool.eq_false_iff.mpr ok

/-- The command discriminator and the successful print-only return. -/
def noCommand : Pin.Body :=
  { Delivery.runner with blocks := [
    ⟨23,r###"        _48 = discriminant((_1.17: std::option::Option<Command>));
        switchInt(move _48) -> [1: bb32, 0: bb24, otherwise: bb5];
"###⟩,
    ⟨24,r###"        _38 = copy (_1.8: bool);
        switchInt(move _38) -> [0: bb26, otherwise: bb25];
"###⟩,
    ⟨25,r###"        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);
        goto -> bb137;
"###⟩] }

def printOptions (image : CommandTrace.Program pin) (isFile : String → Bool)
    (argv : List String) : Option MatchRelG3CliEndpoint.Options := do
  if !Entry.native argv then none else
    let copied ← Entry.copyArgs image.entry.args argv
    if (Argv.pathToProbe copied).any isFile then none else
      let exe :: flags := copied | none
      let sorted ← Flags.normalize flags
      let opts ← Argv.Syntax.readFlags (exe :: sorted)
      if opts.printConfig then some opts else none

/-- Ordinary flag-only launch. The service returns options when Clap
successfully parsed the same vector with an absent subcommand. -/
def standalone (image : CommandTrace.Program pin) (isFile : String → Bool)
    (clap : List String → Option MatchRelG3CliEndpoint.Options) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service) :
    Option Result :=
  if serializers pin.mir then do
    let _ ← printOptions image isFile argv
    let options ← clap argv
    if !noCommand.check (Artifact.rows image.cli) || !options.printConfig then none else
      match Delivery.startup image.delivery options fs fmt with
      | .error script => some ⟨none,Emit.play io script⟩
      | .ok (_,header) => some ⟨none,Emit.play io
          (Delivery.withHeader image.delivery true header (fun _ => .exit 0))⟩
  else none

theorem standalone_return {isFile : String → Bool}
    {clap : List String → Option MatchRelG3CliEndpoint.Options}
    {opts : MatchRelG3CliEndpoint.Options} {cfg : NativeConfig} {header : ByteArray}
    (bound : serializers pin.mir = true)
    (recognized : printOptions image isFile argv = some opts) (parsed : clap argv = some opts)
    (blocks : noCommand.check (Artifact.rows image.cli) = true) (flag : opts.printConfig = true)
    (started : Config.startup (Startup.configInput opts) fs fmt = .ok (cfg,header))
    (returned : (io .header header).fault = none) :
    ∃ result, standalone image isFile clap argv fs fmt io = some result ∧ result.file = none ∧
      Delivery.seen result.trace = ⟨.exit 0,(io .header header).bytes header,ByteArray.empty⟩ := by
  refine ⟨⟨none,Emit.play io (Delivery.withHeader image.delivery true header fun _ => .exit 0)⟩,
    ?_,rfl,?_⟩
  · simp only [standalone,bound,↓reduceIte,recognized,Bind.bind,Option.bind_some,parsed,blocks,flag,
      Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte,Delivery.startup_exact,started]; rfl
  · rw [Delivery.header_return _ _ _ _ returned]
    simp only [Delivery.prepend,Emit.play,Delivery.seen,Emit.stream,ByteArray.append_empty]

end RegexRel.SourceRelation.Checked.HeaderRoute
