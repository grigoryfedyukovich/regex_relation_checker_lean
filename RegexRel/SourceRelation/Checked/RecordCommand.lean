module

public import RegexRel.SourceRelation.Checked.DeviceProfile
public import RegexRel.SourceRelation.Checked.TomlFailure

/-! A command observation contains the raw clock file and the public process
outputs. It contains no write schedule, hook selection or thread identifier.
An unsupported document cannot be reinterpreted as a successful startup. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RecordCommand

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DiagnosticRoute (BinaryReads selection)
open ConfigSnapshot (Snapshot)
open CommandDispatch (Result)
open DeviceProfile (Profile Failure)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open InterruptedProcess (Native)
open ClockSites (Reading)
open CommandBudget (fits resize quote)

set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

def projection : StartupVectors.Clap :=
  ⟨fun v => do
      let p ← StartupVectors.recognize v
      let .relation q := p.command | none
      return ⟨p.options,q⟩,
    fun v => do
      let p ← StartupVectors.recognize v
      let .missing := p.command | none
      return ⟨p.options,false,false⟩,
    fun v => do
      let p ← StartupVectors.recognize v
      let .syntax := p.command | none
      return p.options⟩

structure Input where
  target : String
  lim : Schema.Limits
  probe : String → Bool
  files : BinaryReads String
  args : List String
  config : Snapshot
  clock : ByteArray
  wire : Option ByteArray
  native : Native

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def selected (pr : IntegratedRoute.Program pg) (x : Input) : Except String (List String) :=
  selection pr.original x.probe x.files x.args

def issue (x : Snapshot) (pick : Except String (List String)) : Option String := do
  let .file path bs := x | none
  let .ok args := pick | none
  let parsed ← StartupVectors.recognize args
  guard (path = parsed.options.explicit.getD ConfigReceipt.localPath)
  TomlFailure.body bs

theorem issue_iff (x : Snapshot) (pick : Except String (List String)) (msg : String) :
    issue x pick = some msg ↔
    ∃ path bs args parsed, x = .file path bs ∧ pick = .ok args ∧
      StartupVectors.recognize args = some parsed ∧
      path = parsed.options.explicit.getD ConfigReceipt.localPath ∧
      TomlFailure.body bs = some msg := by
  cases x <;> cases pick <;> simp [issue,Option.bind_eq_some_iff]
  rename_i path bs args
  cases h : StartupVectors.recognize args with
  | none => simp
  | some p =>
    by_cases e : path = p.options.explicit.getD ConfigReceipt.localPath <;> simp [e]

theorem issue_stops {x : Snapshot} {pick : Except String (List String)} {msg : String}
    (bad : issue x pick = some msg) :
    ∃ path bs args parsed, x = .file path bs ∧ pick = .ok args ∧
      StartupVectors.recognize args = some parsed ∧ TomlFailure.body bs = some msg ∧
      Config.load x.files.service parsed.options.explicit =
        ⟨ConfigSnapshot.probeCalls parsed.options.explicit ++ [.read path,.parse],
          .error (.parse path (.document ()))⟩ := by
  obtain ⟨p,b,v,s,rfl,rfl,typed,chosen,h⟩ := (issue_iff ..).mp bad
  exact ⟨p,b,v,s,rfl,rfl,typed,h,TomlFailure.load_stops h chosen⟩

theorem issue_disjoint {x : Snapshot} {pick : Except String (List String)} {msg : String}
    (bad : issue x pick = some msg) : FileCommand.preflight x pick = false := by
  obtain ⟨p,b,v,s,rfl,rfl,_,_,h⟩ := (issue_iff ..).mp bad
  obtain ⟨contents,rfl,no⟩ := TomlFailure.body_no_decode h
  have read : String.fromUTF8? contents.toByteArray = some contents := (MatchJSON.utf8_iff ..).mpr rfl
  cases typed : StartupVectors.recognize v <;>
    simp [FileCommand.preflight,typed,ConfigSnapshot.allowed,ConfigSnapshot.supported,read,no]

def early : Result Unit → Bool
  | .main _ (.stopped .config) | .auxiliary _ => true
  | _ => false

def quiet : Result Unit → Bool
  | .main _ (.stopped .benchmark) => true
  | r => early r

variable (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)

def ordinary (x : Input) (a : Limit) (dev : Profile) (es : List Reading) (f : Failure) :=
  FileCommand.check program help x.target a x.lim projection x.probe x.files x.args x.config
    (dev.service f) es x.wire dev.hook dev.thread x.native

def stop (x : Input) (a : Limit) (dev : Profile) (es : List Reading) (f : Failure) :
    Option (Result Unit) := do
  let msg ← issue x.config (selected program.base.base.route x)
  guard (es = [] ∧ x.wire = none)
  let r ← CommandDispatch.run program help x.target a x.lim projection x.probe x.files
    x.args x.config.files (fun _ => msg) (dev.service f) es x.wire
  guard (early r ∧ FileCommand.observe dev.hook dev.thread r = some x.native)
  return r

def run (x : Input) (a : Limit) (dev : Profile) (es : List Reading) (f : Failure) :=
  if FileCommand.preflight x.config (selected program.base.base.route x) then
    ordinary program help x a dev es f
  else stop program help x a dev es f

variable {x : Input} {a : Limit} {dev : Profile} {es : List Reading} {f : Failure}
    {r : Result Unit} {obs : Delivery.Seen} {ans : Pair}

theorem stop_iff :
    stop program help x a dev es f = some r ↔
    ∃ msg, issue x.config (selected program.base.base.route x) = some msg ∧
      es = [] ∧ x.wire = none ∧
      CommandDispatch.run program help x.target a x.lim projection x.probe x.files x.args
        x.config.files (fun _ => msg) (dev.service f) es x.wire = some r ∧
      early r = true ∧ FileCommand.observe dev.hook dev.thread r = some x.native := by
  constructor
  · intro h
    unfold stop at h
    obtain ⟨msg,hmsg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out,executed,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,check,ret⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : out = r := Option.some.inj ret
    have no : es = [] ∧ x.wire = none := by
      by_contra bad
      simp only [guard,ite_eq_right bad,reduceCtorEq] at ok
    refine ⟨msg,hmsg,no.1,no.2,executed,?_⟩
    by_contra bad
    simp only [guard,ite_eq_right bad,reduceCtorEq] at check
  · rintro ⟨msg,found,empty,none,executed,pre,seen⟩
    unfold stop
    rw [found]
    simp only [guard,empty,none,and_self,↓reduceIte,pure,Bind.bind,Option.bind_some] at executed ⊢
    rw [executed]
    simp [pre,seen]

theorem run_iff :
    run program help x a dev es f = some r ↔
    ordinary program help x a dev es f = some r ∨ stop program help x a dev es f = some r := by
  have ordinary_gate (h : ordinary program help x a dev es f = some r) :
      FileCommand.preflight x.config (selected program.base.base.route x) = true :=
    ((FileCommand.check_iff program help).mp h).1
  have stop_gate (h : stop program help x a dev es f = some r) :
      FileCommand.preflight x.config (selected program.base.base.route x) = false := by
    obtain ⟨_,bad,_⟩ := (stop_iff program help).mp h
    exact issue_disjoint bad
  unfold run
  split <;> grind

theorem report_iff :
    run program help x a dev es f = some (.main obs (.report ans)) ↔
    ordinary program help x a dev es f = some (.main obs (.report ans)) := by
  rw [run_iff]
  exact or_iff_left fun h => by
    obtain ⟨_,_,_,_,_,bad,_⟩ := (stop_iff program help).mp h
    contradiction

def pairCheck (x : Input) (a : Limit) (dev : Profile) (es : List Reading) :
    Option (Result Unit) := do
  let r ← run program help x a dev es .pipe
  if dev = .silent then
    guard (quiet r)
    let other ← run program help x a dev es .full
    guard (quiet other)
  return r

def check (x : Input) (a : Limit) : Option (Result Unit) := do
  let dev ← DeviceProfile.classify x.native
  let es ← ClockWire.read x.clock
  pairCheck program help x a dev es

theorem pair_iff :
    pairCheck program help x a dev es = some r ↔
    run program help x a dev es .pipe = some r ∧
    (dev = .silent → quiet r = true ∧
      ∃ other, run program help x a dev es .full = some other ∧ quiet other = true) := by
  by_cases h : dev = .silent
  · subst dev
    simp [pairCheck,Option.bind_eq_some_iff,guard]
  · simp [pairCheck,h]

theorem check_iff :
    check program help x a = some r ↔
    ∃ dev es, DeviceProfile.classify x.native = some dev ∧ ClockWire.read x.clock = some es ∧
      run program help x a dev es .pipe = some r ∧
      (dev = .silent → quiet r = true ∧
        ∃ other, run program help x a dev es .full = some other ∧ quiet other = true) := by
  unfold check
  constructor
  · intro h
    obtain ⟨d,cd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rows,bytes,run⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨d,rows,cd,bytes,(pair_iff program help).mp run⟩
  · rintro ⟨d,rows,cd,bytes,run⟩
    exact Option.bind_eq_some_iff.mpr ⟨d,cd,Option.bind_eq_some_iff.mpr
      ⟨rows,bytes,(pair_iff program help).mpr run⟩⟩

theorem both_errors (ok : check program help x a = some r)
    (silent : x.native.status = -6 ∧ x.native.err = ByteArray.empty) :
    ∃ es, ClockWire.read x.clock = some es ∧
      ∀ reason, ∃ out, run program help x a .silent es reason = some out ∧ quiet out = true := by
  obtain ⟨d,t,kind,read,yes,both⟩ := (check_iff program help).mp ok
  have h := (DeviceProfile.silent_iff _).mpr silent
  obtain rfl := Option.some.inj (h.symm.trans kind)
  obtain ⟨first,second⟩ := both rfl
  refine ⟨t,read,?_⟩
  intro reason
  cases reason
  · exact ⟨r,yes,first⟩
  · exact second

end RegexRel.SourceRelation.Checked.RecordCommand
