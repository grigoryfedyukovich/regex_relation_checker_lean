module

public import RegexRel.SourceRelation.Checked.StartupAcquisition
public import RegexRel.SourceRelation.Checked.ClapArgumentOrder
public import RegexRel.SourceRelation.Checked.RecordCommand

/-! A pre-dispatch outcome binds the first failure, or a commandless
configuration print, to the selected vector and its output frame. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StartupPublication

open SourceMatch
open InterruptedProcess (Native)
open RecordCommand (Input)

inductive Kind where
  | benchmark
  | argument
  | configuration
  | missingCommand
  | configOnly
  deriving DecidableEq

structure Claim where
  kind : Kind
  argv : Option (List String)
  complete : Native
  deriving DecidableEq

def refusal (kind : Kind) (argv : Option (List String)) (msg : String) : Claim :=
  ⟨kind,argv,⟨2,.empty,(msg ++ "\n").toUTF8⟩⟩

/-- If the same pathname is reached as benchmark and configuration, the
two observations come from one stable file. Distinct paths need no comparison. -/
def coherent (x : Input) (parsed : StartupVectors.Parsed) : Bool :=
  let path := parsed.options.explicit.getD ConfigReceipt.localPath
  if Argv.pathToProbe (Argv.rewrite x.args) = some path then
    match x.config with
    | .file file bytes => decide (file = path ∧ x.probe path = true ∧ x.files.readBytes path = .ok bytes)
    | _ => !(x.probe path)
  else true

theorem same_file {x : Input} {parsed : StartupVectors.Parsed} {p : String}
    (path : parsed.options.explicit.getD ConfigReceipt.localPath = p)
    (candidate : Argv.pathToProbe (Argv.rewrite x.args) = some p)
    (present : x.probe p = true) :
    coherent x parsed = true ↔ ∃ bytes, x.config = .file p bytes ∧
      x.files.readBytes p = .ok bytes := by
  cases h : x.config <;> simp [coherent,path,candidate,present,h]

def configured (program : DiagnosticRoute.Program cli lib)
    (x : Input) (argv : List String) (parsed : StartupVectors.Parsed) : Option Claim := do
  guard (coherent x parsed)
  match ← StartupAcquisition.decode x.config parsed.options with
  | .error r =>
    return ⟨.configuration,some argv,⟨Int.ofNat r.code.toNat,r.out,r.err⟩⟩
  | .ok (_,header) =>
    let .missing := parsed.command | none
    if parsed.options.printConfig then
      return ⟨.configOnly,some argv,⟨0,header,.empty⟩⟩
    else return refusal .missingCommand (some argv) program.code.message

def planned (program : DiagnosticRoute.Program cli lib)
    (x : Input) : Option Claim := do
  guard (Entry.native x.args)
  match DiagnosticRoute.selection program.benchmark x.probe x.files x.args with
  | .error problem =>
    guard (x.config = .defaults)
    return refusal .benchmark none problem
  | .ok argv =>
    guard (Entry.native argv)
    match StartupVectors.recognize argv with
    | none =>
      guard (x.config = .defaults)
      let err ← ClapArgumentOrder.diagnostic argv
      return ⟨.argument,some argv,⟨2,.empty,err.toUTF8⟩⟩
    | some parsed => configured program x argv parsed

def check (program : DiagnosticRoute.Program cli lib) (x : Input) : Option Claim :=
  if x.clock = .empty ∧ x.wire = none then
    (planned program x).filter (fun c => x.native == c.complete)
  else none

variable {program : DiagnosticRoute.Program cli lib} {x : Input} {c : Claim}

theorem check_iff :
    check program x = some c ↔
      x.clock = .empty ∧ x.wire = none ∧ planned program x = some c ∧
      x.native = c.complete := by
  by_cases ready : x.clock = .empty ∧ x.wire = none
  · simp [check,ready,Option.filter_eq_some_iff]
  · exact iff_of_false (by simp [check,ready]) (fun h => ready ⟨h.1,h.2.1⟩)

theorem benchmark_order (native : Argv.Native x.args)
    (stops : DiagnosticRoute.selection program.benchmark x.probe x.files x.args = .error msg) :
    planned program x = some c ↔
      x.config = .defaults ∧ c = refusal .benchmark none msg := by
  by_cases before : x.config = .defaults <;>
    simp [planned,(Entry.native_iff _).mpr native,stops,guard,before,eq_comm]

theorem argument_order {argv : List String}
    (native : Argv.Native x.args) (replacement : Argv.Native argv)
    (picked : DiagnosticRoute.selection program.benchmark x.probe x.files x.args = .ok argv)
    (err : ClapArgumentOrder.diagnostic argv = some stderr) :
    planned program x = some c ↔ x.config = .defaults ∧
      c = ⟨.argument,some argv,⟨2,.empty,stderr.toUTF8⟩⟩ := by
  by_cases before : x.config = .defaults <;>
    simp [planned,(Entry.native_iff _).mpr native,(Entry.native_iff _).mpr replacement,
      picked,ClapArgumentOrder.no_dispatch err,err,guard,before,eq_comm]

theorem selected_configuration {argv : List String} {parsed : StartupVectors.Parsed}
    (native : Argv.Native x.args) (replacement : Argv.Native argv)
    (picked : DiagnosticRoute.selection program.benchmark x.probe x.files x.args = .ok argv)
    (parse : StartupVectors.recognize argv = some parsed) :
    planned program x = configured program x argv parsed := by
  simp [planned,(Entry.native_iff _).mpr native,(Entry.native_iff _).mpr replacement,
    picked,parse,guard]

theorem requires_same_file {argv : List String} {parsed : StartupVectors.Parsed} {p : String}
    (found : configured program x argv parsed = some c)
    (path : parsed.options.explicit.getD ConfigReceipt.localPath = p)
    (candidate : Argv.pathToProbe (Argv.rewrite x.args) = some p)
    (present : x.probe p = true) :
    ∃ bytes, x.config = .file p bytes ∧ x.files.readBytes p = .ok bytes := by
  apply (same_file path candidate present).mp
  by_contra bad
  simp [configured,guard,bad] at found

theorem configOnly_values {argv : List String} {parsed : StartupVectors.Parsed}
    (found : configured program x argv parsed = some c)
    (only : c.kind = .configOnly) :
    parsed.command = .missing ∧ parsed.options.printConfig = true ∧
    ∃ raw effective header, ConfigSnapshot.Raw x.config parsed.options.explicit raw ∧
      effective = Config.writes parsed.options.flags raw ∧ RegexConfig.ValidConfig effective ∧
      MatchRelG3Config.executableDisplay true effective = .ok header ∧
      c = ⟨.configOnly,some argv,⟨0,header,.empty⟩⟩ := by
  unfold configured at found
  obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨out,decoded,chosen⟩ := Option.bind_eq_some_iff.mp after
  cases out with
  | error r =>
    have eq := Option.some.inj chosen
    subst c
    contradiction
  | ok pair =>
    obtain ⟨effective,header⟩ := pair
    cases h : parsed.command <;> simp only [h] at chosen
    next =>
      cases prints : parsed.options.printConfig <;> simp [prints,pure] at chosen
      · subst c
        contradiction
      · subst c
        obtain ⟨raw,origin,written,valid,bytes⟩ := StartupAcquisition.accepted_stores decoded
        exact ⟨rfl,rfl,raw,effective.values,header,origin,written,valid,by
          simpa only [prints] using bytes,rfl⟩
    all_goals contradiction

/-- Validated configuration for a real command belongs to its later
dispatcher, even when the invocation also prints a configuration header. -/
theorem resumes_command {argv : List String} {parsed : StartupVectors.Parsed} {cfg header}
    (valid : StartupAcquisition.decode x.config parsed.options = some (.ok (cfg,header)))
    (command : parsed.command ≠ .missing) :
    configured program x argv parsed = none := by
  by_cases gate : coherent x parsed = true
  · cases h : parsed.command <;> simp_all [configured,guard]
  · simp [configured,guard,gate]

theorem paired (p : DiagnosticRoute.Program cli lib) (q : DiagnosticRoute.Program other otherLib)
    (x : Input) :
    check p x = check q x := by
  have sel : DiagnosticRoute.selection p.benchmark x.probe x.files x.args =
      DiagnosticRoute.selection q.benchmark x.probe x.files x.args := by
    unfold DiagnosticRoute.selection DiagnosticRoute.expand
    rw [FailureRoute.paired_expansion p.benchmark q.benchmark]
  have message : p.code.message = q.code.message := by rw [p.exactCode,q.exactCode]
  simp only [check,planned,sel,configured, message]

/-- The checked vector and snapshot cannot validate a second native output
even when a competing route uses the same exit status. -/
theorem competing_output (accepted : check program x = some c) {other : Native}
    (different : other ≠ x.native) :
    check program {x with native := other} = none := by
  cases h : check program {x with native := other} with
  | none => rfl
  | some d =>
    obtain ⟨_,_,picked,seen⟩ := check_iff.mp accepted
    obtain ⟨_,_,pickedOther,seenOther⟩ := check_iff.mp h
    change planned program x = some d at pickedOther
    obtain rfl := Option.some.inj (picked.symm.trans pickedOther)
    exact False.elim (different (seenOther.trans seen.symm))

theorem excludes_late_evidence (late : x.clock ≠ .empty ∨ x.wire ≠ none) :
    check program x = none := by
  cases h : check program x with
  | none => rfl
  | some out =>
    obtain ⟨clock,wire,_,_⟩ := check_iff.mp h
    rcases late with bad | bad <;> contradiction

end RegexRel.SourceRelation.Checked.StartupPublication
