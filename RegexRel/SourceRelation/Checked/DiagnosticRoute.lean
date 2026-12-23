module

public import RegexRel.SourceRelation.Checked.PublicationRoute
public import RegexRel.SourceRelation.Checked.Flags

/-! The first-party no-subcommand branch and the byte boundary of the
benchmark reader. The environment supplies file probes, raw file reads,
OS error Display, Clap agreement, configuration services and write
receipts. The UTF-8 decision is computed before comment filtering or
tokenization. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.DiagnosticRoute

open SourceMatch
open MatchRelG3CliEndpoint (Options Format)

def runner : StartupRoute.Body :=
  ⟨"fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {",""⟩

/-- The prefix reaches configuration, optional header printing and the
no-subcommand result. The guarded capture changes one temporary and
the return block number in this prefix. -/
def runPrefix : String :=
  r###"    bb0: {
        _7 = &(_1.0: std::option::Option<std::path::PathBuf>);
        _6 = Option::<PathBuf>::as_deref(move _7) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = load_config(move _6) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _4 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>(move _5, const ZeroSized: {closure@src/main.rs:464:18: 464:25}) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _8 = discriminant(_3);
        switchInt(move _8) -> [0: bb6, 1: bb7, otherwise: bb5];
    }

    bb5: {
        unreachable;
    }

    bb6: {
        _10 = move ((_3 as Continue).0: regexrel::Config);
        _2 = move _10;
        _12 = &_1;
        _13 = &mut _2;
        _11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];
    }

    bb7: {
        _9 = move ((_3 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _9) -> [return: bb137, unwind unreachable];
    }

    bb8: {
        _17 = move _2;
        _16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _15 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>(move _16, const ZeroSized: {closure@src/main.rs:467:18: 467:25}) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _14 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _18 = discriminant(_14);
        switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb5];
    }

    bb12: {
        _20 = move ((_14 as Continue).0: regexrel::Config);
        _2 = copy _20;
        _21 = copy (_1.8: bool);
        switchInt(move _21) -> [0: bb23, otherwise: bb14];
    }

    bb13: {
        _19 = move ((_14 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _19) -> [return: bb137, unwind unreachable];
    }

    bb14: {
        _26 = &_2;
        _25 = toml::to_string_pretty::<Config>(copy _26) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _24 = Result::<std::string::String, toml::ser::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:470:64: 470:71}>(move _25, const ZeroSized: {closure@src/main.rs:470:64: 470:71}) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _23 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _24) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _27 = discriminant(_23);
        switchInt(move _27) -> [0: bb18, 1: bb19, otherwise: bb5];
    }

    bb18: {
        _29 = move ((_23 as Continue).0: std::string::String);
        _22 = move _29;
        _33 = &_22;
        _32 = (move _33,);
        _213 = no_retag copy (_32.0: &std::string::String);
        _35 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _213) -> [return: bb20, unwind unreachable];
    }

    bb19: {
        _28 = move ((_23 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _28) -> [return: bb137, unwind unreachable];
    }

    bb20: {
        _34 = [move _35];
        _36 = const b"\xc0\x01\n\x00";
        _37 = &_34;
        _31 = Arguments::<'_>::new::<4, 1>(move _36, copy _37) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        _30 = std::io::_print(move _31) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        drop(_22) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        _48 = discriminant((_1.17: std::option::Option<Command>));
        switchInt(move _48) -> [1: bb32, 0: bb24, otherwise: bb5];
    }

    bb24: {
        _38 = copy (_1.8: bool);
        switchInt(move _38) -> [0: bb26, otherwise: bb25];
    }

    bb25: {
        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);
        goto -> bb137;
    }

    bb26: {
        _40 = &(_1.14: std::option::Option<DrawKindArg>);
        _39 = Option::<DrawKindArg>::is_some(move _40) -> [return: bb27, unwind unreachable];
    }

    bb27: {
        switchInt(move _39) -> [0: bb30, otherwise: bb28];
    }

    bb28: {
        _43 = const "a regex is required with --draw; example: regexrel --draw nfa 'a+b'";
        _42 = <str as ToOwned>::to_owned(move _43) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        _41 = (const INPUT_ERROR_EXIT, move _42);
        _0 = Result::<u8, (u8, std::string::String)>::Err(move _41);
        goto -> bb137;
    }

    bb30: {
        _46 = const "a subcommand is required; run 'regexrel --help'";
        _45 = <str as ToOwned>::to_owned(move _46) -> [return: bb31, unwind unreachable];
    }

    bb31: {
        _44 = (const INPUT_ERROR_EXIT, move _45);
        _0 = Result::<u8, (u8, std::string::String)>::Err(move _44);
        goto -> bb137;
    }
"###

def tail (dropPc returnPc : Nat) : List String :=
  [s!"    bb{dropPc}: " ++ "{",
    s!"        drop(_1) -> [return: bb{returnPc}, unwind unreachable];", "    }", "",
    s!"    bb{returnPc}: " ++ "{", "        return;", "    }"]

def admitted (run : List String) : Bool :=
  let original := (Artifact.rows runPrefix).dropLast
  let guarded := ((Artifact.rows ((runPrefix.replace "bb137" "bb138").replace "_213" "_217")).dropLast)
  let fixed := (Artifact.rows ((runPrefix.replace "bb137" "bb135").replace "_213" "_208")).dropLast
  (fixed.isPrefixOf run && (run.drop (run.length - 7)) == tail 135 136) ||
  (original.isPrefixOf run && (run.drop (run.length - 7)) == tail 137 138) ||
    (guarded.isPrefixOf run && (run.drop (run.length - 7)) == tail 138 139)

def missingMessage : String := "a subcommand is required; run 'regexrel --help'"

structure Code where
  message : String
  failure : UInt8
  deriving DecidableEq

def expected : Code := ⟨missingMessage,2⟩

def operands (rows : List String) : Option Code := do
  let run ← runner.select rows
  guard (admitted run)
  if run.drop (run.length - 7) == tail 135 136 then
    guard ((CliFix04.checkedCode rows 26049).isSome)
  let message ← StartupRoute.operand run "        _46 = const \"" "\";"
  return ⟨message, ← Delivery.readConstant rows "INPUT_ERROR_EXIT"⟩

structure Program (cli lib : String) where
  benchmark : FailureRoute.Program cli
  startup : StartupRoute.Program lib cli
  code : Code
  selected : operands (Artifact.rows cli) = some code
  exactCode : code = expected

def decode (cli lib : String) : Option (Program cli lib) := do
  let benchmark ← FailureRoute.decode cli
  let startup ← StartupRoute.decode lib cli
  match h : operands (Artifact.rows cli) with
  | none => none
  | some code =>
    if exactCode : code = expected then some ⟨benchmark,startup,code,h,exactCode⟩ else none

structure BinaryReads (I : Type) where
  readBytes : String → Except I ByteArray
  display : I → String

inductive ReadError (I : Type) where
  | io (error : I)
  | invalidUtf8
  deriving DecidableEq

/-- The successful read side of std::fs::read_to_string is a strict
UTF-8 decode. In particular, an invalid sequence in a discarded comment
still fails. The fixed InvalidData display is the pinned Rust service
contract. Only OS errors are handed to the external Display function. -/
def text (read : Except I ByteArray) : Except (ReadError I) String :=
  match read with
  | .error e => .error (.io e)
  | .ok bytes =>
    match String.fromUTF8? bytes with
    | none => .error .invalidUtf8
    | some s => .ok s

def invalidMessage : String := "stream did not contain valid UTF-8"

def reads (fs : BinaryReads I) : FailureRoute.Reads (ReadError I) :=
  ⟨fun file => text (fs.readBytes file), fun
    | .io e => fs.display e
    | .invalidUtf8 => invalidMessage⟩

theorem text_ok (r : Except I ByteArray) (s : String) :
    text r = .ok s ↔ r = .ok s.toUTF8 := by
  cases r with
  | error => simp [text]
  | ok bytes =>
    cases h : String.fromUTF8? bytes with
    | none =>
      simp only [text,h,reduceCtorEq,Except.ok.injEq,false_iff]
      intro equal
      have t := (MatchJSON.utf8_iff _ _).mpr (show bytes = s.toUTF8 from equal)
      rw [h] at t
      contradiction
    | some val =>
      simp only [text,h,Except.ok.injEq]
      constructor
      · intro equal
        subst val
        exact (MatchJSON.utf8_iff _ _).mp h
      · intro equal
        exact Option.some.inj (h.symm.trans ((MatchJSON.utf8_iff _ _).mpr equal))

theorem text_invalid (r : Except I ByteArray) :
    text r = .error .invalidUtf8 ↔ ∃ b, r = .ok b ∧ ¬ b.IsValidUTF8 := by
  cases r with
  | error => simp [text]
  | ok bytes =>
    unfold text String.fromUTF8?
    by_cases valid : bytes.IsValidUTF8 <;> simp [valid]

def expand (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args : List String) : Except String (Option (List String)) :=
  FailureRoute.expand p.code probe (reads fs) (Argv.rewrite args)

/-- The exact argv given to Clap. A successful replacement is taken
verbatim. Its last token is not a second candidate filename. -/
def selection (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args : List String) : Except String (List String) :=
  (expand p probe fs args).map (·.getD (Argv.rewrite args))

def invalidDiagnostic (path : String) : String :=
  FailureRoute.expected.readFailure.apply path invalidMessage

theorem invalid_file (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args : List String) {file : String} {bytes : ByteArray}
    (path : Argv.pathToProbe (Argv.rewrite args) = some file)
    (present : probe file = true)
    (read : fs.readBytes file = .ok bytes) (bad : ¬ bytes.IsValidUTF8) :
    expand p probe fs args = .error (invalidDiagnostic file) := by
  have failed : text (fs.readBytes file) = .error .invalidUtf8 :=
    (text_invalid _).mpr ⟨bytes,read,bad⟩
  rw [expand,FailureRoute.expand,FailureRoute.path_exact p,path]
  simp [FailureRoute.selectedFile,reads,failed,present,p.exactCode,invalidDiagnostic]

theorem replaced (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args argv : List String) :
    expand p probe fs args = .ok (some argv) ↔
      ∃ file contents tokens, Argv.pathToProbe (Argv.rewrite args) = some file ∧
        probe file = true ∧ fs.readBytes file = .ok contents.toUTF8 ∧
        FailureRoute.tokenize p.code (FailureRoute.strip p.code contents) = .ok tokens ∧
        tokens ≠ [] ∧ argv = (Argv.rewrite args).dropLast ++ tokens := by
  simp only [expand,FailureRoute.expanded_iff p,reads,text_ok]

theorem selected_replacement (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args argv : List String)
    (h : expand p probe fs args = .ok (some argv)) :
    selection p probe fs args = .ok argv := by
  simp [selection,h,Except.map]

theorem selected_direct (p : FailureRoute.Program cli) (probe : String → Bool)
    (fs : BinaryReads I) (args : List String)
    (h : (Argv.pathToProbe (Argv.rewrite args)).any probe = false) :
    selection p probe fs args = .ok (Argv.rewrite args) := by
  have empty : expand p probe fs args = .ok none :=
    (FailureRoute.expand_none_iff p probe (reads fs) _).mpr h
  simp [selection,empty,Except.map]

def launch (p : FailureRoute.Program cli) (delivery : Delivery.Program cli)
    (svc : Startup.Services) (fs : BinaryReads I) (args : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue) :
    Emit.Script :=
  FailureRoute.launch p delivery svc (reads fs) args config fmt next

theorem invalid_launch (p : FailureRoute.Program cli) (delivery : Delivery.Program cli)
    (svc : Startup.Services) (fs : BinaryReads I) (args : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue)
    (io : Emit.Service) {file : String} {bytes : ByteArray}
    (path : Argv.pathToProbe (Argv.rewrite args) = some file)
    (present : svc.isFile file = true) (read : fs.readBytes file = .ok bytes)
    (bad : ¬ bytes.IsValidUTF8) :
    let frame := (invalidDiagnostic file ++ "\n").toUTF8
    Delivery.seen (Emit.play io (launch p delivery svc fs args config fmt next)) =
      Delivery.commit false 2 frame (io .diagnostic frame) :=
  FailureRoute.launch_failure p delivery svc (reads fs) args config fmt next io
    (invalid_file p svc.isFile fs args path present read bad)

theorem paired_launch {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (original : FailureRoute.Program pg.image.cli) (guarded : FailureRoute.Program pg.candidate.cli)
    (svc : Startup.Services) (fs : BinaryReads I) (args : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue) :
    FailureRoute.guarded pg guarded svc (reads fs) args config fmt next =
      launch original pg.image.delivery svc fs args config fmt next :=
  FailureRoute.guarded_exact pg original guarded svc (reads fs) args config fmt next

def recognizeMissing (argv : List String) : Option Options := do
  let exe :: flags := argv | none
  let ordered ← Flags.normalize flags
  Argv.Syntax.readFlags (exe :: ordered)

structure ClapFields where
  options : Options
  hasCommand : Bool
  hasDraw : Bool

/-- Agreement on the selected vector includes the absence of both the
command and draw value. Clap refusals remain a separate service outcome. -/
def MissingClap (parsed : List String → Option ClapFields) (argv : List String) : Prop :=
  ∀ o, recognizeMissing argv = some o → parsed argv = some ⟨o,false,false⟩

def missingBody (c : Code) (print : Bool) : Emit.Script :=
  if print then .exit 0 else
    Delivery.rejectAt false c.failure (c.message ++ "\n").toUTF8

def noCommand (p : Program cli lib) (delivery : Delivery.Program original) (stores : Entry.Stores)
    (o : Options) (config : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) : Option Emit.Script := do
  match ← StartupRoute.startup p.startup.code stores o config fmt with
  | .error e => some (Emit.reject e.code e.err)
  | .ok (_, header) =>
    some (Delivery.withHeader delivery o.printConfig header (fun _ => missingBody p.code o.printConfig))

theorem no_command_exact (p : Program cli lib) (delivery : Delivery.Program cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (o : Options) (config : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    noCommand p delivery entry.stores o config fmt =
      some (match Config.startup (Startup.configInput o) config fmt with
        | .error e => Emit.reject e.code e.err
        | .ok (_,header) => if o.printConfig then
            Emit.Script.step (.write .header header) (fun _ => .exit 0)
          else Emit.reject 2 (missingMessage ++ "\n").toUTF8) := by
  simp only [noCommand,StartupRoute.startup_exact p.startup loaded,Bind.bind,Option.bind_some,
    p.exactCode,delivery.checked,Delivery.withHeader,missingBody]
  cases Config.startup (Startup.configInput o) config fmt with
  | error => rfl
  | ok value =>
    cases value
    cases o.printConfig <;> rfl

/-- The refusal has a single stderr write. The configuration-only
success has a single stdout write. Either receipt can short-write or
prevent the exit. -/
theorem no_command_seen (p : Program cli lib) (delivery : Delivery.Program cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (o : Options) (config : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) {script : Emit.Script}
    (started : noCommand p delivery entry.stores o config fmt = some script) :
    Delivery.seen (Emit.play io script) =
      match Config.startup (Startup.configInput o) config fmt with
      | .error e => Delivery.commit false e.code e.err (io .diagnostic e.err)
      | .ok (_,header) =>
        if o.printConfig then Delivery.commit true 0 header (io .header header)
        else
          let frame := (missingMessage ++ "\n").toUTF8
          Delivery.commit false 2 frame (io .diagnostic frame) := by
  rw [no_command_exact p delivery loaded] at started
  cases status : Config.startup (Startup.configInput o) config fmt with
  | error e =>
    rw [status] at started
    cases started
    exact Delivery.rejection _ _ _
  | ok value =>
    obtain ⟨cfg,header⟩ := value
    rw [status] at started
    cases flag : o.printConfig
    · simp only [flag,Bool.false_eq_true,↓reduceIte] at started ⊢
      cases started
      exact Delivery.rejection _ _ _
    · simp only [flag,↓reduceIte] at started ⊢
      cases started
      cases receipt : io .header header <;>
        simp [Delivery.seen,Emit.play,Emit.response,receipt,Emit.Receipt.fault,
          Emit.Trace.push,Emit.stream,Emit.Site.channel,Delivery.commit]

theorem paired_no_command (p : Program cli lib) (q : Program candidate lib)
    (delivery : Delivery.Program cli) (stores : Entry.Stores) (o : Options)
    (config : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    noCommand p delivery stores o config fmt = noCommand q delivery stores o config fmt := by
  simp only [noCommand,p.startup.exactCode,q.startup.exactCode,p.exactCode,q.exactCode]

def missing (p : Program cli lib) (delivery : Delivery.Program original) (stores : Entry.Stores)
    (probe : String → Bool) (fs : BinaryReads I) (args : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) : Option Emit.Script :=
  match selection p.benchmark probe fs args with
  | .error e => some (Delivery.fileError delivery e)
  | .ok selected => do
    let o ← recognizeMissing selected
    noCommand p delivery stores o config fmt

theorem missing_selected (p : Program cli lib) (delivery : Delivery.Program original)
    (stores : Entry.Stores) (probe : String → Bool) (fs : BinaryReads I) (args selected : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S)
    {parsed : List String → Option ClapFields} {script : Emit.Script}
    (h : selection p.benchmark probe fs args = .ok selected)
    (clap : MissingClap parsed selected)
    (run : missing p delivery stores probe fs args config fmt = some script) :
    ∃ o, parsed selected = some ⟨o,false,false⟩ ∧ noCommand p delivery stores o config fmt = some script := by
  simp only [missing,h] at run
  obtain ⟨o,recognized,started⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨o,clap o recognized,started⟩

theorem paired_missing (p : Program cli lib) (q : Program candidate lib)
    (delivery : Delivery.Program cli) (stores : Entry.Stores)
    (probe : String → Bool) (fs : BinaryReads I) (args : List String)
    (config : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) :
    missing q delivery stores probe fs args config fmt = missing p delivery stores probe fs args config fmt := by
  unfold missing selection expand
  rw [FailureRoute.paired_expansion q.benchmark p.benchmark]
  cases FailureRoute.expand p.benchmark.code probe (reads fs) (Argv.rewrite args) <;>
    simp only [Except.map,paired_no_command p q]

/-- The guarded evidence continuation uses bytes observed from the file
and the same selected replacement vector as Clap. -/
theorem publication_observed {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {σ : Type} [BEq σ] [LawfulBEq σ]
    (program : IntegratedRoute.Program pg) (digest : KeyRoute.Feed → σ)
    {svc : Startup.Services} {files : BinaryReads J} {args : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
    {io : Emit.Service} {raw : List ClockSites.Reading}
    {file : ByteArray} {claim : Delivery.Seen}
    (clap : ∀ argv, expand program.candidate svc.isFile files args = .ok (some argv) →
      HeaderRoute.Clap svc argv)
    (accepted : PublicationRoute.check program target early a limits svc (reads files) args fs fmt io raw file claim =
      true) :
    ∃ replacement l price pk,
      expand program.candidate svc.isFile files args = .ok (some replacement) ∧
      IntegratedRoute.Agreement program digest target early a limits (PublicationRoute.afterExpansion svc)
        replacement fs fmt io raw file claim l price pk ∧
      Delivery.seen (Emit.play io (FailureRoute.guarded pg.guarded program.candidate svc (reads files) args fs fmt
        (fun _ _ => PublicationRoute.body pg l pk))) = claim := by
  obtain ⟨replacement,l,price,pk,expanded,agree,seen⟩ :=
    PublicationRoute.observed program digest (fun argv h =>
      clap argv ((PublicationRoute.expanded_args_iff ..).mp h)) accepted
  exact ⟨replacement,l,price,pk,(PublicationRoute.expanded_args_iff ..).mp expanded,agree,seen⟩

end RegexRel.SourceRelation.Checked.DiagnosticRoute
