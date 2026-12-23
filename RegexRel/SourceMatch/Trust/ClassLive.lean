module

public import RegexRel.SourceMatch.Trust.ClassLiveWalk
public import RegexRel.SourceMatch.Trust.ClassLiveRows

/-! Run the class allocation checks as the scanner reaches its union calls,
then publish the live result and hand it to the surrounding grammar. The
comparison theorem relates this execution to the reference class meter
without running the reference scanner in the executable path. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLive

open ClassFramesCore (Scan Ending)
open ClassUnionStorage (Buffer ready)
open ClassLiveWalk (admits ending ofScan raised)
open ClassLoopFrames (always)
open MatchRelB2MirEndpoint (defaultAddress)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open ParserSites (Result abortAt)
open OnlineCuts (Ledger Scope Plan Models issue inspect succeed)
open NestedParserStorage (ceiling classRun classLeaf)
open NestedFrames (project erase)
open LiveBudget (follow)

def publication (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start stop : Nat) (invert : Bool) (acc : Buffer) : Result (List Interval × Nat) :=
  match CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
      im.norm.classes.sh.program policy.alphabet invert acc.rows with
  | some (.ok rows) => .ok (rows,stop)
  | _ => .error (abortAt s.state.input start)

def closingValue (s : ClassRoute.Ready) (start count : Nat) (acc : Buffer) :
    Result (List Interval × Nat) → Result Parsed
  | .error fault => .error fault
  | .ok (rows,stop) =>
    match ClassFrames.closeTree ParserReleases.canonical s start stop count acc rows with
    | some (.ok tree, _) => .ok tree
    | _ => .error (abortAt s.state.input start)

def finish (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (scope : Scope) (inverted : Bool) : Ending → Ledger (Result (Parsed × Nat))
  | .error _ source =>
    let fault := source ()
    OnlinePublication.finish policy.alphabet i Buffer.empty (.error fault) (fun _ => .error fault) scope
  | .closed stop count acc =>
    let output := publication im policy s i stop inverted acc
    OnlinePublication.finish policy.alphabet i acc output (fun _ => closingValue s i count acc output) scope
  | .refused p => ⟨[],.error (ClassLiveWalk.proposal scope 0 p)⟩

def classPlan (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Plan Parsed := fun scope =>
  match ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s (admits scope) i with
  | some (invert,scanned) => ofScan scope (finish im.base.base policy s i scope invert) 0 scanned
  | none => issue scope .classEnd i ceiling fun _ => succeed (.error (abortAt s.state.input i))

private theorem class_output (im : ClassCleanup.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    (ClassCleanup.classNode im defaultAddress policy s i).output = ParserSites.classAt policy s.state.input i := by
  rw [ClassCleanup.class_node_output,CharsetMatch.class_node_exact,ClassMatch.class_node_exact,
    ClassCompilation.class_node_exact,ShorthandRoute.class_node_exact,EscapeRoute.class_node_exact,
    ClassRoute.class_node_exact,ClassEscape.class_exact]
  exact MatchRelB2MirClassRefine.decode_class_exact _ _ _ _ _

private theorem local_class (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (opens : nextChar s.state.input i = some '[') :
    OnlineCuts.localResult policy s.state.input i = ParserSites.classAt policy s.state.input i := by
  rw [OnlineCuts.localResult,ParserSites.atomStep,opens]
  rfl

private theorem class_failure (im : ClassCleanup.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (fault : ParserSites.Fault)
    (bad : (ClassAllocationPrefix.entries im.program im.base.norm.classes.sh.esc policy s i).scan.ending =
      .error fault) :
    (ClassCleanup.classNode im defaultAddress policy s i).output = .error fault := by
  have earlier := ClassAllocationPrefix.entries_projects im.program im.base.norm.classes.sh.esc policy s i
  have rangeError : (ClassCleanup.ranges im defaultAddress policy s i).output = .error fault := by
    simp only [ClassCleanup.ranges,earlier,ClassAllocationPrefix.Bracket.output,
      ClassAllocationPrefix.Scan.output,bad,Except.map,RecursiveCleanup.Run.prepend_output]
  exact ClassFrames.decode_err _ _ _ _ _ _ rangeError

private theorem class_value (im : ClassCleanup.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (invert : Bool) (out : Scan) (stop count : Nat) (acc : Buffer) (rows : List Interval)
    (read : ClassFrames.scan ParserReleases.canonical im.base defaultAddress policy s always i =
      some (invert,out)) (ended : out.ending = .closed stop count acc)
    (made : CharsetMatch.publish im.base.ops.program im.base.norm.program im.base.norm.classes.program
      im.base.norm.classes.sh.program policy.alphabet invert acc.rows = some (.ok rows))
    (shape : RustIntervals.Normalized rows) :
    closingValue s i count acc (.ok (rows,stop)) =
      (ClassCleanup.classNode im defaultAddress policy s i).output := by
  have earlier := ClassFrames.erase_canonical im defaultAddress policy s i
  unfold ClassFrames.run at earlier
  rw [read] at earlier
  simp only [Bind.bind,Option.bind_some] at earlier
  rw [ended] at earlier
  change erase (NestedFrames.before out.trace
    (ClassFrames.finish ParserReleases.canonical im.base policy s i stop count invert acc)) = _ at earlier
  rw [ClassFrames.finish_return _ _ _ _ _ _ _ _ _ made shape] at earlier
  have known := congrArg Prod.fst (Option.some.inj earlier)
  have closed := ClassFrames.close_tree_return s i stop count acc rows shape
  rw [closingValue,closed]
  cases result : (ClassCleanup.classNode im defaultAddress policy s i).output with
  | error fault =>
    simp only [project,result,ParserFrames.raw,Except.mapError] at known
    contradiction
  | ok tree =>
    simp only [project,result,ParserFrames.raw,Except.mapError] at known
    exact congrArg Except.ok (Except.ok.inj known)

private theorem reference_close (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (result : Result (List Interval × Nat))
    (read : (ClassUnionBudget.run im defaultAddress policy (ceiling-1) s i).output = .ok result) :
    classRun im policy s i =
      OnlinePublication.closing policy.alphabet (ClassUnionBudget.run im defaultAddress policy (ceiling-1) s i)
        result := by
  unfold classRun ClassPublicationTimeline.run
  dsimp only
  rw [read]
  cases result <;> rfl

def reference (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) : ClassUnionBudget.Checked :=
  ClassUnionBudget.run im defaultAddress policy (ceiling-1) s i

inductive Terminal (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (inv : Bool) : Ending → Prop where
  | fault (err : MatchRelA4Unsupported.FrontendError) (source : Unit → ParserSites.Fault)
      (metered : (reference im policy s i).output = .ok (.error (source ())))
      (value : (ClassCleanup.classNode im.base defaultAddress policy s i).output = .error (source ())) :
      Terminal im policy s i inv (.error err source)
  | closed (stop count : Nat) (acc : Buffer) (rows : List Interval)
      (retained : (reference im policy s i).meter.retained = acc)
      (computed : publication im.base.base policy s i stop inv acc = .ok (rows,stop))
      (metered : (reference im policy s i).output = .ok (.ok (rows,stop)))
      (value : closingValue s i count acc (.ok (rows,stop)) =
        (ClassCleanup.classNode im.base defaultAddress policy s i).output) :
      Terminal im policy s i inv (.closed stop count acc)

/-- The successful union receipt and terminal source result come from an
unrestricted walk of the decoded scanner. This witness is used to compare
both byte and site limits after the metered path has executed. -/
theorem reference_scan (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) :
    let cls := im.base.base.norm.classes.sh.esc.cls
    ∃ inv next full,
      ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i = some (inv,next) ∧
      ClassFramesCore.walk ParserReleases.canonical im.base.base defaultAddress policy s always i
        (s.state.input.toList.length + 1) false next 0 Buffer.empty = some full ∧
      (reference im policy s i).meter.accepted = full.unions.map (·.frame) ∧
      (reference im policy s i).meter.result = .ok () ∧ Terminal im policy s i inv full.ending := by
  let cls := im.base.base.norm.classes.sh.esc.cls
  let inv := ClassLoop.negated ClassLoop.control s.state.input i
  let next := i + if inv then 2 else 1
  have start : ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i =
      some (inv,next) := by
    rw [ClassRoute.controls_exact,ClassRoute.negate_exact]
  let old := ClassAllocationPrefix.entries ClassCleanup.canonical im.base.base.norm.classes.sh.esc policy s i
  have inverted : old.inverted = inv := by
    unfold old ClassAllocationPrefix.entries
    change (match ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i with
      | none => ({ inverted := false, scan := ⟨[],.error (abortAt s.state.input i),[]⟩ } :
          ClassAllocationPrefix.Bracket)
      | some (inverted, j) => ⟨inverted,ClassAllocationPrefix.walk ClassCleanup.canonical
          im.base.base.norm.classes.sh.esc policy s i (s.state.input.toList.length + 1) false j 0⟩).inverted = _
    rw [start]
  obtain ⟨full,success,projection⟩ := ClassFrames.scan_projects im.base.base defaultAddress policy s i
  change ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s always i =
    some (old.inverted,full) at success
  rw [inverted,ClassFrames.scan_at _ _ _ _ _ _ _ _ _ start] at success
  obtain ⟨_,fullRun,paired⟩ := Option.map_eq_some_iff.mp success
  have fullRun : ClassFramesCore.walk ParserReleases.canonical im.base.base defaultAddress policy s always i
      (s.state.input.toList.length + 1) false next 0 Buffer.empty = some full := by
    cases Prod.mk.inj paired |>.2
    exact fullRun
  have normal : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s always i =
    some (inv,full) := by rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ start,fullRun]; rfl
  change ClassLoopFrames.Projects im.base.base defaultAddress policy [] 0 old.scan full at projection
  have imCanonical := (ClassCleanup.decode_exact im.base.checked).2.1
  have legacy : ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i = old := by
    rw [imCanonical]
  let u := reference im policy s i
  obtain ⟨final,meter,owns⟩ := ClassLiveRows.walk_meters im defaultAddress policy s i _ false next 0
    Buffer.empty full ClassUnionStorage.ready_empty (by decide) fullRun
  rw [projection.members] at meter
  have oldMeter : u.meter = ⟨full.unions.map (·.frame),final,.ok ()⟩ := by
    unfold u reference ClassUnionBudget.run
    dsimp only
    rw [legacy]
    exact meter
  refine ⟨inv,next,full,start,fullRun,congrArg ClassUnionBudget.Meter.accepted oldMeter,
    congrArg ClassUnionBudget.Meter.result oldMeter,?_⟩
  cases ended : old.scan.ending with
  | error fault =>
    have terminal := projection.ending
    unfold ClassLoopFrames.EndProject at terminal
    rw [ended] at terminal
    rw [terminal]
    have earlier : u.output = .ok (.error fault) := by
      have source : (ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy (ceiling-1))
        Buffer.empty old.scan.members).result = .ok () := congrArg ClassUnionBudget.Meter.result meter
      unfold u reference ClassUnionBudget.run
      dsimp only
      rw [legacy]
      simp only [source,ended,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact .fault _ (fun _ => fault) earlier (class_failure im.base policy s i fault (by rw [legacy]; exact ended))
  | ok stop =>
    have terminal := projection.ending
    unfold ClassLoopFrames.EndProject at terminal
    rw [ended] at terminal
    obtain ⟨acc,_,_,closed,shape,_⟩ := terminal
    rw [Nat.zero_add] at closed
    rw [closed] at owns ⊢
    change final = acc at owns
    have retained : u.meter.retained = acc := (congrArg ClassUnionBudget.Meter.retained oldMeter).trans owns
    let rows := if inv then RustCharsetAlphabet.complement policy.alphabet acc.rows
      else RustCharsetAlphabet.clipped policy.alphabet acc.rows
    obtain ⟨published,normalRows⟩ := ClassFramesRows.publish_rows im.base.base policy.alphabet inv acc.rows shape
    change CharsetMatch.publish im.base.base.ops.program im.base.base.norm.program im.base.base.norm.classes.program
      im.base.base.norm.classes.sh.program policy.alphabet inv acc.rows = some (.ok rows) at published
    have earlier : u.output = .ok (.ok (rows,stop)) := by
      unfold u reference ClassUnionBudget.run
      dsimp only
      rw [legacy]
      simp only [meter,ended,inverted,Bind.bind,Except.bind,Pure.pure,Except.pure,owns,published]
    have computed : publication im.base.base policy s i stop inv acc = .ok (rows,stop) := by
      simp only [publication,published]
    have actualValue := class_value im.base policy s i inv full stop old.scan.members.length acc rows
      normal closed published normalRows.2
    exact .closed stop old.scan.members.length acc rows retained computed earlier actualValue

theorem class_exact (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) (opens : nextChar s.state.input i = some '[') :
    Models (classPlan im policy s i)
      (classLeaf (classRun im policy s i) (OnlineCuts.localResult policy s.state.input i)) := by
  intro scope
  obtain ⟨inv,next,full,start,fullRun,accepted,success,terminal⟩ := reference_scan im policy s i
  obtain ⟨limited,gated,projected⟩ := ClassLiveWalk.limit_walk im.base.base defaultAddress policy s scope
    (finish im.base.base policy s i scope inv) i _ false next 0 0 Buffer.empty full fullRun
  have actual : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s (admits scope) i =
    some (inv,limited) := by
    rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ start,gated]
    rfl
  unfold classPlan
  rw [actual,projected]
  let u := reference im policy s i
  have mapped : full.unions.map (raised scope) = OnlinePublication.charged scope u := by
    simp only [OnlinePublication.charged,show u.meter.accepted = _ from accepted,List.map_map,Function.comp_def]
    rfl
  rw [mapped,local_class policy s i opens,← class_output im.base policy s i]
  generalize arrived : full.ending = last at terminal ⊢
  cases terminal with
  | fault err source earlier parsed =>
    rw [reference_close im policy s i (.error (source ())) earlier,parsed]
    change follow scope.room (OnlinePublication.charged scope u)
      (inspect (OnlinePublication.finish policy.alphabet i u.meter.retained
        (.error (source ())) (fun _ => .error (source ())) scope)) = _
    exact OnlinePublication.finish_exact scope policy.alphabet i u (.error (source ())) (fun _ => .error (source ()))
  | closed stop count acc rows retained computed earlier parsed =>
    rw [reference_close im policy s i (.ok (rows,stop)) earlier,← parsed]
    change follow scope.room (OnlinePublication.charged scope u)
      (inspect (OnlinePublication.finish policy.alphabet i acc (publication im.base.base policy s i stop inv acc)
        (fun _ => closingValue s i count acc (publication im.base.base policy s i stop inv acc)) scope)) = _
    rw [computed,← retained]
    exact OnlinePublication.finish_exact scope policy.alphabet i u (.ok (rows,stop)) _

theorem represents (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready) :
    OnlineCuts.ClassPlan im policy s.state.input s (classPlan im policy s) :=
  class_exact im policy s

end RegexRel.SourceMatch.Trust.ClassLive
