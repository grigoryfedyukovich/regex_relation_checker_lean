module

public import RegexRel.SourceMatch.Trust.PartialMissProcess
public import RegexRel.SourceMatch.Resource.PartialSurvey

/-! The built-in Antimirov process accepts a separate work allowance for
the survivor preflight. The same pass computes the earlier heap and
stack quote. Failed reservations stop the preflight before another
lookup, resolver invocation or survivor profile visit. -/

public section
namespace RegexRel.SourceMatch.Trust.PartialSurveyProcess

open Resource
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode orient send worker)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open RustResidualAlgebra (Reg)
open MatchRelD1MirInit (antimirovInitial)
open ResidualRoutes (Rates)
open PartialMissProcess (Quote)
open PartialSurvey (Summary)

structure Price where
  route : Quote
  survey : Summary
  deriving DecidableEq, Repr

inductive Decline where
  | wrongBackend
  | operands (reason : Refusal)
  | work (cut : PartialSurvey.Cut)
  | heap (needed : Nat)
  | stack (needed : Nat)

private def survey (r : Rates) (native : NativeConfig) (sel : Selection) (tree : Parsed)
    (pattern subject : String) (limit : Option Nat) : Except PartialSurvey.Cut Summary :=
  let dir := mode sel.orientation
  let expr := orient dir tree.expr
  let start := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
  let cfg := Anti.config (native.request pattern subject)
  PartialSurvey.run r.residual Builtin.hashes.partials cfg.cap start (send dir subject) limit

private def assemble (sel : Selection) (tree : Parsed) (subject : String)
    (plan : ResidualRoutes.Plan) (q : Summary) : Price :=
  ⟨⟨plan,DerivativeGraphBudget.refineAccount tree (mode sel.orientation) subject plan.base,
    q.padding,q.sorting⟩,q⟩

def estimate (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) (limit : Option Nat) : Except Decline Price :=
  if worker sel.backend = .antimirov then do
    let tree ← (prepare native pattern subject).mapError Decline.operands
    let q ← (survey r native sel tree pattern subject limit).mapError Decline.work
    match ResidualRoutes.plan r native sel pattern subject json header tree with
    | none => .error .wrongBackend
    | some plan => .ok (assemble sel tree subject plan q)
  else .error .wrongBackend

def check (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header heap stack work : Nat) : Except Decline Price := do
  let p ← estimate r native sel pattern subject json header (some (min work (2^63 - 1)))
  if p.route.memory.accepts heap then
    if p.route.stack ≤ stack ∧ p.route.stack < 2^63 then
      .ok p
    else .error (.stack p.route.stack)
  else .error (.heap p.route.memory.total)

private theorem estimated {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {limit : Option Nat} {p : Price} :
    estimate r native sel pattern subject json header limit = .ok p ↔
      worker sel.backend = .antimirov ∧ ∃ tree plan,
        prepare native pattern subject = .ok tree ∧
        ResidualRoutes.plan r native sel pattern subject json header tree = some plan ∧
        survey r native sel tree pattern subject limit = .ok p.survey ∧
        assemble sel tree subject plan p.survey = p := by
  by_cases family : worker sel.backend = .antimirov
  · simp only [estimate,family,ite_true,true_and]
    cases ready : prepare native pattern subject with
    | error => simp [Except.mapError,Bind.bind,Except.bind]
    | ok tree =>
      cases read : survey r native sel tree pattern subject limit with
      | error => simp [Except.mapError,Bind.bind,Except.bind,read]
      | ok q =>
        cases planned : ResidualRoutes.plan r native sel pattern subject json header tree with
        | none => simp [Except.mapError,Bind.bind,Except.bind,read,planned]
        | some route =>
          simp [Except.mapError,Bind.bind,Except.bind,read,planned]
          constructor
          · intro eq
            have counts : q = p.survey := congrArg Price.survey eq
            exact ⟨counts,by rw [← counts]; exact eq⟩
          · rintro ⟨eq,price⟩
            exact eq.symm ▸ price
  · simp [estimate,family]

theorem bounded_iff {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header available : Nat} {p : Price} :
    estimate r native sel pattern subject json header (some available) = .ok p ↔
      estimate r native sel pattern subject json header none = .ok p ∧ p.survey.units ≤ available := by
  constructor
  · intro done
    obtain ⟨family,tree,plan,ready,planned,swept,price⟩ := estimated.mp done
    obtain ⟨unbounded,room⟩ := PartialSurvey.bounded_iff.mp swept
    exact ⟨estimated.mpr ⟨family,tree,plan,ready,planned,unbounded,price⟩,room⟩
  · rintro ⟨done,room⟩
    obtain ⟨family,tree,plan,ready,planned,swept,price⟩ := estimated.mp done
    exact estimated.mpr ⟨family,tree,plan,ready,planned,
      PartialSurvey.bounded_iff.mpr ⟨swept,room⟩,price⟩

theorem same_quote {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {p : Price}
    (done : estimate r native sel pattern subject json header none = .ok p) :
    PartialMissProcess.estimate r native sel pattern subject json header = .ok (some p.route) := by
  obtain ⟨family,tree,plan,ready,planned,swept,price⟩ := estimated.mp done
  let dir := mode sel.orientation
  let expr := orient dir tree.expr
  let start := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
  let cfg := Anti.config (native.request pattern subject)
  obtain ⟨summary,run,pad,sort⟩ := PartialSurvey.unbounded r.residual Builtin.hashes.partials
    cfg.cap start (send dir subject)
  have same : summary = p.survey := Except.ok.inj (run.symm.trans swept)
  subst summary
  refine PartialMissProcess.estimated.mpr ⟨family,tree,plan,ready,?_,?_⟩
  · simp [ResidualDrainRoutes.estimate,ResidualRoutes.estimate,family,ready,planned,Except.map]
  · rw [← price]
    unfold assemble PartialMissProcess.refineQuote PartialMissProcess.callSets
    rw [pad,sort]

theorem check_iff {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header heap stack work : Nat} {p : Price} :
    check r native sel pattern subject json header heap stack work = .ok p ↔
      estimate r native sel pattern subject json header none = .ok p ∧
      p.survey.units ≤ work ∧ p.survey.units < 2^63 ∧
      p.route.memory.total ≤ heap ∧ p.route.memory.total < 2^63 ∧
      p.route.stack ≤ stack ∧ p.route.stack < 2^63 := by
  have limited : p.survey.units ≤ min work (2^63 - 1) ↔
      p.survey.units ≤ work ∧ p.survey.units < 2^63 := by
    rw [Nat.le_min]
    omega
  have slots : (p.survey.units ≤ min work (2^63 - 1) ∧
      p.route.memory.total ≤ heap ∧ p.route.memory.total < 2^63 ∧
      p.route.stack ≤ stack ∧ p.route.stack < 2^63) ↔
      p.survey.units ≤ work ∧ p.survey.units < 2^63 ∧
      p.route.memory.total ≤ heap ∧ p.route.memory.total < 2^63 ∧
      p.route.stack ≤ stack ∧ p.route.stack < 2^63 := by
    rw [limited,and_assoc]
  rw [← slots,← and_assoc,← bounded_iff]
  unfold check
  cases found : estimate r native sel pattern subject json header (some (min work (2^63 - 1))) with
  | error => simp [Bind.bind,Except.bind]
  | ok current =>
    simp only [Bind.bind,Except.bind,Except.ok.injEq]
    by_cases mem : current.route.memory.accepts heap = true
    · have bytes := RouteStorage.accepts_iff.mp mem
      by_cases frames : current.route.stack ≤ stack ∧ current.route.stack < 2^63
      · rw [ite_eq_left mem,ite_eq_left frames,Except.ok.injEq]
        exact ⟨fun eq => ⟨eq,eq ▸ bytes.1,eq ▸ bytes.2,eq ▸ frames.1,eq ▸ frames.2⟩,And.left⟩
      · simp only [mem,ite_true,frames,ite_false,reduceCtorEq,false_iff]
        rintro ⟨rfl,_,_,a,b⟩
        exact frames ⟨a,b⟩
    · have denied : current.route.memory.accepts heap = false := Bool.eq_false_iff.mpr mem
      simp only [denied,Bool.false_eq_true,ite_false,reduceCtorEq,false_iff]
      rintro ⟨rfl,a,b,_,_⟩
      exact mem (RouteStorage.accepts_iff.mpr ⟨a,b⟩)

variable {I S : Type} {files : ProcessPin.Files} {image : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat} {clock : Public.Time}

theorem process {r : Rates} {heap stack work : Nat} {p : Price}
    (pin : ProcessPin.load files = some image)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (admission : check r native request.options.selection request.pattern request.subject
      request.options.json header.size heap stack work = .ok p)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    p.survey.units ≤ work ∧ p.survey.units < 2^63 ∧
    p.route.memory.total ≤ heap ∧ p.route.memory.total < 2^63 ∧
    p.route.stack ≤ stack ∧ p.route.stack < 2^63 ∧
    ∃ tree receipt, prepare native request.pattern request.subject = .ok tree ∧
      ResidualDrain.pinnedSchedule files.builtin.publicFiles.nfa.mir = true ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header receipt ∧
      RouteStorage.Phases r.phases files request fs native header clock ns tree p.route.route.base receipt ∧
      PartialMissProcess.Live p.route tree request fs header clock ns receipt ∧
      PartialMissProcess.Certified r.residual p.route
        (request.job fs (planFor tree).states (planFor tree).edges) clock native
        request.options.selection receipt := by
  obtain ⟨done,units,width,mem,memWidth,stk,stkWidth⟩ := check_iff.mp admission
  have cost := same_quote done
  have budget := (PartialMissProcess.limits_iff cost).mpr ⟨mem,memWidth,stk,stkWidth⟩
  obtain ⟨old,tree,receipt,oldPrice,ready,_,_,_,_,scheduled,pub,phases,live,certified⟩ :=
    PartialMissProcess.process pin ordinary startup budget time rendered
  have eq := Option.some.inj (Except.ok.inj (oldPrice.symm.trans cost))
  subst old
  exact ⟨units,width,mem,memWidth,stk,stkWidth,tree,receipt,ready,scheduled,pub,phases,live,certified⟩

end RegexRel.SourceMatch.Trust.PartialSurveyProcess
