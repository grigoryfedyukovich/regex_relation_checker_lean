module

public import RegexRel.SourceRelation.Checked.StartupEvidence

/-! Check the early Syntax command using the captured dispatch, promotion,
library constant and the actual write boundary. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SyntaxStartup

open SourceMatch DiagnosticRoute
open MatchRelG3CliEndpoint (Options Format)

def branch : String :=
  r###"    bb32: {
        _47 = &(((_1.17: std::option::Option<Command>) as Some).0: Command);
        _50 = &_47;
        _214 = no_retag copy (*_50);
        _51 = discriminant((*_214));
        switchInt(move _51) -> [5: bb34, otherwise: bb33];
    }

    bb33: {
        _49 = const false;
        goto -> bb35;
    }

    bb34: {
        _49 = const true;
        goto -> bb35;
    }

    bb35: {
        switchInt(move _49) -> [0: bb40, otherwise: bb36];
    }

    bb36: {
        _55 = const run::promoted[0];
        _54 = (move _55,);
        _215 = no_retag copy (_54.0: &&str);
        _57 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _215) -> [return: bb37, unwind unreachable];
    }

    bb37: {
        _56 = [move _57];
        _58 = const b"\xc0\x00";
        _59 = &_56;
        _53 = Arguments::<'_>::new::<2, 1>(move _58, copy _59) -> [return: bb38, unwind unreachable];
    }

    bb38: {
        _52 = std::io::_print(move _53) -> [return: bb39, unwind unreachable];
    }

    bb39: {
        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);
        goto -> bb137;
    }
"###

def guardedBranch : String :=
  branch.replace "_214" "_218" |>.replace "_215" "_219" |>.replace "bb137" "bb138"

def promoted : StartupRoute.Body :=
  ⟨"const run::promoted[0]: &&str = {", r###"    bb0: {
        _1 = const regexrel::parser::SYNTAX_HELP;
        _0 = &_1;
        return;
    }
}"###⟩

def admits (cli : String) : Bool := Id.run do
  let rows := Artifact.rows cli
  let some run := runner.select rows | return false
  let afterMissing := run.dropWhile (· != "    bb32: {")
  let reached := afterMissing.takeWhile (· != "    bb40: {")
  let fix04Branch := branch.replace "_214" "_209" |>.replace "_215" "_210" |>.replace "bb137" "bb135"
  return DiagnosticRoute.admitted run && promoted.check rows &&
    (reached == Artifact.rows branch || reached == Artifact.rows guardedBranch ||
      ((CliFix04.checkedCode rows 26049).isSome && reached == Artifact.rows fix04Branch)) &&
    afterMissing.contains "    bb40: {"

def help (lib : String) : Option ByteArray := do
  let encoded ← StartupRoute.operand (Artifact.rows lib) "const SYNTAX_HELP: &str = const \"" "\";"
  let s ← FailureRoute.literal encoded
  return s.toUTF8

structure Program (cli lib : String) where
  startup : DiagnosticRoute.Program cli lib
  frame : ByteArray
  checked : admits cli = true
  serializers : HeaderRoute.serializers lib = true
  linked : help lib = some frame

def decode (cli lib : String) : Option (Program cli lib) := do
  let startup ← DiagnosticRoute.decode cli lib
  if ok : admits cli then
    if serializers : HeaderRoute.serializers lib then
      match h : help lib with
      | none => none
      | some frame => some ⟨startup,frame,ok,serializers,h⟩
    else none
  else none

theorem same_frame (before : Program cli lib) (after : Program candidate lib) :
    before.frame = after.frame :=
  Option.some.inj (before.linked.symm.trans after.linked)

def recognize (selected : List String) : Option Options := do
  let "syntax" :: rev := selected.reverse | none
  recognizeMissing rev.reverse

def write (frame : ByteArray) : Emit.Script :=
  .step (.write .text frame) (fun _ => .exit 0)

def run (p : Program cli lib) (delivery : Delivery.Program original) (stores : Entry.Stores)
    (o : Options) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    Option Emit.Script := do
  match ← StartupRoute.startup p.startup.startup.code stores o fs fmt with
  | .error e => some (Emit.reject e.code e.err)
  | .ok (_,header) => some (Delivery.withHeader delivery o.printConfig header (fun _ => write p.frame))

theorem run_exact (p : Program cli lib) (delivery : Delivery.Program cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (o : Options) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    run p delivery entry.stores o fs fmt =
      some (match Config.startup (Startup.configInput o) fs fmt with
        | .error e => Emit.reject e.code e.err
        | .ok (_,header) => Delivery.withHeader delivery o.printConfig header (fun _ => write p.frame)) := by
  simp only [run,StartupRoute.startup_exact p.startup.startup loaded,Bind.bind,Option.bind_some]
  cases Config.startup (Startup.configInput o) fs fmt <;> rfl

theorem paired_run (before : Program cli lib) (after : Program candidate lib)
    (delivery : Delivery.Program cli) (stores : Entry.Stores) (o : Options)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    run before delivery stores o fs fmt = run after delivery stores o fs fmt := by
  simp only [run,before.startup.startup.exactCode,after.startup.startup.exactCode,same_frame before after]

structure Claim where
  invocation : StartupEvidence.Invocation
  calls : List (StartupEvidence.Action × Emit.Receipt)
  observed : Delivery.Seen
  evidence : Option ByteArray
  deriving DecidableEq

def claim (invoked : StartupEvidence.Invocation) (trace : Emit.Trace) : Claim :=
  ⟨invoked,trace.events.map (fun (a,r) => (StartupEvidence.action a,r)),
    Delivery.seen trace,none⟩

def selected (p : Program cli lib) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) : Option StartupEvidence.Invocation := do
  let .ok expanded := expand p.startup.benchmark probe files args | none
  match expanded with
  | none => some ⟨Argv.rewrite args,none⟩
  | some v => some ⟨v,Argv.pathToProbe (Argv.rewrite args)⟩

/-- The service supplies the reached Clap Syntax value. The checked argv
reader computes its global options and rejects a disagreeing projection. -/
def parse (syntaxClap : List String → Option Options) (argv : List String) : Option Options := do
  let o ← recognize argv
  guard (decide (syntaxClap argv = some o))
  return o

theorem parse_iff (actual : List String → Option Options) (argv : List String) (o : Options) :
    parse actual argv = some o ↔ recognize argv = some o ∧ actual argv = some o := by
  unfold parse
  cases h : recognize argv with
  | none => simp
  | some r =>
    by_cases agrees : actual argv = some r
    · simp [guard,agrees]
    · simp [guard,agrees]
      intro equal
      subst r
      exact agrees

def observe (p : Program cli lib) (delivery : Delivery.Program original) (stores : Entry.Stores)
    (probe : String → Bool) (files : BinaryReads J) (syntaxClap : List String → Option Options)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option Claim := do
  guard (Entry.native args && raw.isEmpty)
  let invoked ← selected p probe files args
  let o ← parse syntaxClap invoked.argv
  let script ← run p delivery stores o fs fmt
  return claim invoked (Emit.play io script)

def check (p : Program cli lib) (delivery : Delivery.Program original) (stores : Entry.Stores)
    (probe : String → Bool) (files : BinaryReads J) (syntaxClap : List String → Option Options)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (reported : Claim) : Bool :=
  decide (observe p delivery stores probe files syntaxClap args fs fmt io raw = some reported)

theorem paired_observe (before : Program cli lib) (after : Program candidate lib)
    (delivery : Delivery.Program cli) (stores : Entry.Stores)
    (probe : String → Bool) (files : BinaryReads J) (syntaxClap : List String → Option Options)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) :
    observe before delivery stores probe files syntaxClap args fs fmt io raw =
      observe after delivery stores probe files syntaxClap args fs fmt io raw := by
  have choose : selected before probe files args = selected after probe files args := by
    simp only [selected,expand,FailureRoute.paired_expansion before.startup.benchmark after.startup.benchmark]
  simp only [observe,choose,paired_run before after]

theorem accepted (p : Program cli lib) (delivery : Delivery.Program cli) {entry : Entry.Program}
    (loaded : Entry.decode cli = some entry)
    {probe : String → Bool} {files : BinaryReads J} {syntaxClap : List String → Option Options}
    {args : List String} {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
    {io : Emit.Service} {raw : List ClockSites.Reading} {reported : Claim}
    (ok : check p delivery entry.stores probe files syntaxClap args fs fmt io raw reported = true) :
    Argv.Native args ∧ raw = [] ∧ reported.evidence = none ∧
    selected p probe files args = some reported.invocation ∧
    ∃ o, recognize reported.invocation.argv = some o ∧ syntaxClap reported.invocation.argv = some o ∧
      reported = claim reported.invocation (Emit.play io
        (match Config.startup (Startup.configInput o) fs fmt with
        | .error e => Emit.reject e.code e.err
        | .ok (_,header) => Delivery.withHeader delivery o.printConfig header (fun _ => write p.frame))) := by
  have observed := of_decide_eq_true ok
  unfold observe at observed
  by_cases h : Entry.native args && raw.isEmpty
  · obtain ⟨native,empty⟩ := Bool.and_eq_true_iff.mp h
    simp only [guard,h,↓reduceIte,Bind.bind,pure,Option.bind_some] at observed
    obtain ⟨invoked,chosen,parsed⟩ := Option.bind_eq_some_iff.mp observed
    obtain ⟨o,fields,rest⟩ := Option.bind_eq_some_iff.mp parsed
    rw [run_exact p delivery loaded] at rest
    obtain ⟨recognized,actual⟩ := (parse_iff ..).mp fields
    cases rest
    exact ⟨(Entry.native_iff _).mp native,List.isEmpty_iff.mp empty,rfl,chosen,o,recognized,actual,rfl⟩
  · simp [guard,h] at observed


theorem complete (p : Program cli lib) (delivery : Delivery.Program cli) {entry : Entry.Program}
    (loaded : Entry.decode cli = some entry)
    {probe : String → Bool} {files : BinaryReads J} {syntaxClap : List String → Option Options}
    {args : List String} {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
    {io : Emit.Service} {invoked : StartupEvidence.Invocation} {o : Options}
    (native : Argv.Native args) (chosen : selected p probe files args = some invoked)
    (recognized : recognize invoked.argv = some o) (clap : syntaxClap invoked.argv = some o) :
    check p delivery entry.stores probe files syntaxClap args fs fmt io [] (claim invoked
      (Emit.play io (match Config.startup (Startup.configInput o) fs fmt with
        | .error e => Emit.reject e.code e.err
        | .ok (_,header) => Delivery.withHeader delivery o.printConfig header (fun _ => write p.frame)))) =
      true := by
  have fields := (parse_iff syntaxClap invoked.argv o).mpr ⟨recognized,clap⟩
  simp [check,observe,guard,(Entry.native_iff _).mpr native,chosen,fields,run_exact p delivery loaded]

end RegexRel.SourceRelation.Checked.SyntaxStartup
