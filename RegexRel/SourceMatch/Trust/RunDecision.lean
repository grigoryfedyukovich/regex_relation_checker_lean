module
public import RegexRel.GuardRelease
public import RegexRel.SourceMatch.Trust.LiveForward

/-! The Match answer uses the exact arena returned by the suspended builder.
Its resource indices are the tree's computed costs. The search limit is the
caller's cap, even when the tree is smaller. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42
open MatchRelG3RawNfa (NativeConfig resultRecord)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3Lift (Wire)
open LiveBuild (Built)
open PublicMatchExecution (Analysis)
open RustParserRecursive (Parsed)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {files : PublicPin.Files} {cfg : NativeConfig} {time : Public.Time} {text input : String}

inductive Reply where
  | parse (e : FrontendError)
  | build (r : Guarded.BuildReport)
  | worker (wire : Wire)

inductive Decision (cfg : NativeConfig) (text input : String) (time : Public.Time) : Reply → Prop where
  | parse (e : FrontendError)
      (first : Guarded.FirstOf (Guarded.order cfg (.empty text) time.measured.buildMs) (.parse .regex e)) :
      Decision cfg text input time (.parse e)
  | build (r : Guarded.Refusal)
      (first : Guarded.FirstOf (Guarded.order cfg (.empty text) time.measured.buildMs) (.build r)) :
      Decision cfg text input time (.build (Guarded.reportOf r))
  | worker (tree : Parsed) (n : Nat) (w : NativeConfig) (y : MatchReport.Record)
      (parsed : Guarded.parse cfg text = .ok tree)
      (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
      (budget : Guarded.remaining cfg time.measured.buildMs = some w)
      (deadline : w.deadline.toNat = cfg.deadline.toNat - time.measured.buildMs)
      (sameCap : w.cap = cfg.cap)
      (settings : y.cfg = cfg.settings)
      (total : y.total = MatchJSON.sum y.phases 0)
      (width : y.total < 2^128)
      (answer : Public.Answer (Public.Fit (ArenaPlan.reserve tree) time w text input)
        (Public.Member cfg text input) y) :
      Decision cfg text input time (.worker (some (.ok (.inl y),[.graph,.expression])))

def finish (c : Live.Certificate files) (cfg : NativeConfig) (built : Built) (a : Analysis) : Reply :=
  .worker (Guarded.restore cfg (MatchCleanup.finish c.parser.frame.base.base.analyzerExit
    built.tree built.graph a.report a.validation))

theorem parse_decision (time : Public.Time) (input : String) {e : FrontendError}
    (parsed : Guarded.parse cfg text = .error e) : Decision cfg text input time (.parse e) := by
  apply Decision.parse
  apply (Guarded.refusal_first ..).mp
  simp [Guarded.prepare,Guarded.read,parsed]

def refused (c : Live.Certificate files) (reason : Guarded.Reason) (states : Nat) : Reply :=
  .build (c.guards.build.report ⟨.regex,reason,⟨states,none⟩⟩)

theorem size_decision (c : Live.Certificate files) (time : Public.Time) (input : String)
    {tree : Parsed} {err : Size.Refusal} (parsed : Guarded.parse cfg text = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .error err) :
    Decision cfg text input time (refused c (.size err) 0) := by
  rw [refused,BuildGuard.Program.report_eq]
  apply Decision.build
  apply (Guarded.refusal_first ..).mp
  simp [Guarded.prepare,Guarded.read,Guarded.sizes,RegexScalarCodec.Operand.ast,parsed,sized]

theorem late_decision (c : Live.Certificate files) (input : String)
    {tree : Parsed} {n : Nat} (parsed : Guarded.parse cfg text = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
    (late : Guarded.remaining cfg time.measured.buildMs = none) :
    Decision cfg text input time (refused c .timeout n) := by
  rw [refused,BuildGuard.Program.report_eq]
  apply Decision.build
  apply (Guarded.refusal_first ..).mp
  simp [Guarded.prepare,Guarded.read,Guarded.sizes,RegexScalarCodec.Operand.ast,parsed,sized,late]

theorem tight_domain (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length)
    {tree : Parsed} {n : Nat} {w : NativeConfig} (parsed : Guarded.parse cfg text = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
    (left : Guarded.remaining cfg time.measured.buildMs = some w) :
    Public.Domain (ArenaPlan.reserve tree) time w text input ∧
      RegexSourceLanguage.TextAdmission w.policy text.toList ∧ Parse.run w text = .ok tree := by
  let p : Guarded.Ready := ⟨.single (.source text tree.expr),⟨n,none⟩,w⟩
  have h : Guarded.prepare cfg (.empty text) time.measured.buildMs = .ok p := by
    simp [Guarded.prepare,Guarded.read,Guarded.sizes,RegexScalarCodec.Operand.ast,parsed,sized,left,p]
  obtain ⟨d,grammar⟩ := Guarded.match_domain scope clock h
  have read : ParserSites.parse w.policy text = .ok tree := by
    rw [(Guarded.remaining_some left).2.2.2.1]
    exact Guarded.parse_ok parsed
  refine ⟨⟨rfl,d.parser,d.subjectBytes,d.capacity,clock,?_⟩,grammar,(Parse.run_ok ..).mpr read⟩
  intro other otherParsed
  change ParserSites.parse w.policy text = .ok other at otherParsed
  rw [read] at otherParsed
  cases otherParsed
  exact ((ArenaPlan.space_iff ..).mp
    (ArenaPlan.reserve_minimal ((ArenaPlan.space_iff ..).mpr ⟨d.machine,d.room tree read⟩)).1).2

private theorem paid_analysis (c : FrameMatch.Certificate files)
    {tree : Parsed} {graph : RustNfaArena.Nfa} {wire : MatchRelG3Lift.Out}
    (width : text.utf8ByteSize < 2^64) (parsed : Parse.run cfg text = .ok tree)
    (built : Build.run (ArenaPlan.reserve tree) tree = some graph)
    (done : NestedMatch.execute c (ArenaPlan.reserve tree) time cfg text input =
      some (.ok wire,[.graph,.expression])) :
    ∃ a, ForwardMatch.analyze c.base (ArenaPlan.reserve tree) time cfg graph input = some a ∧
      MatchCleanup.finish c.base.base.analyzerExit tree graph a.report a.validation =
        some (.ok wire,[.graph,.expression]) := by
  obtain ⟨r,ran,returned⟩ := Option.map_eq_some_iff.mp done
  have observed : ∃ a, r.analysis = some a := by
    obtain ⟨reader,entry,ok⟩ := NestedMatch.entered c cfg text width
    rw [parsed] at ok
    have path := ran
    rw [NestedMatch.run,NestedMatch.finish,NestedMatch.prepare,entry] at path
    obtain ⟨⟨prepared,drops,events⟩,yes,next⟩ := Option.bind_eq_some_iff.mp path
    simp only [NestedMatch.prepareUsing,Option.map_some,Bind.bind,Option.bind_some,
      NestedFrames.Receipt.visible,ok] at yes
    obtain ⟨g,_,same⟩ := Option.bind_eq_some_iff.mp yes
    cases same
    obtain ⟨a,_,step⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨o,_,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact ⟨a,rfl⟩
  obtain ⟨a,has⟩ := observed
  obtain ⟨_,t,g,_,_,read,got,_,work,clean,_⟩ :=
    NestedMatch.returned_analysis c _ _ _ _ _ width ran has
  rw [parsed] at read
  cases read
  rw [built] at got
  cases got
  exact ⟨a,work,clean.trans (congrArg some returned)⟩

private theorem refresh (cfg : NativeConfig) (t : Public.Time) (g : RustNfaArena.Nfa)
    (s : String) (r : RustNfaMatch.Report) :
    let y := resultRecord cfg t.measured g t.worker s r
    y.total = MatchJSON.sum y.phases 0 := by
  dsimp only [resultRecord,MatchReport.afterCheck]
  split
  · rfl
  · rw [MatchReport.assemble]; rfl

theorem analysis_decision (c : Live.Certificate files)
    (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length)
    {built : Built} {n : Nat} {w : NativeConfig}
    (parsed : Guarded.parse cfg text = .ok built.tree)
    (sized : Size.required built.tree.expr cfg.cap.toNat = .ok n)
    (graph : Build.run (ArenaPlan.reserve built.tree) built.tree = some built.graph)
    (left : Guarded.remaining cfg time.measured.buildMs = some w) :
    ∃ a, ForwardMatch.analyze c.parser.frame.base (ArenaPlan.reserve built.tree) time w built.graph input = some a ∧
      a.validation = .ok () ∧ Decision cfg text input time (finish c cfg built a) := by
  obtain ⟨domain,grammar,read⟩ := tight_domain scope clock parsed sized left
  have result := (NestedMatch.full_return c.parser.frame domain).2
  obtain ⟨tree,g,r,worker,obs,detail,returned,ans⟩ := result.admitted.mp grammar
  have sz := scope.bytes text (by simp)
  obtain ⟨a,ran,clean⟩ := paid_analysis c.parser.frame (by omega) read graph returned
  have valid : a.validation = .ok () := by
    have eq := clean
    rw [MatchCleanup.finish_exact c.parser.frame.base.base.analyzerChecked time w text input] at eq
    cases v : a.validation with
    | error e => rw [v] at eq; cases eq
    | ok u => rfl
  refine ⟨a,ran,valid,?_⟩
  obtain ⟨_,budget,cap,policy,_⟩ := Guarded.remaining_some left
  have member : Public.Member cfg text input = Public.Member w text input := by
    unfold Public.Member
    rw [policy]
  rw [finish,clean,Guarded.restore]
  refine Decision.worker built.tree n w {resultRecord w time.measured g time.worker input r with cfg := cfg.settings} parsed sized left budget cap rfl (refresh w time g input r) detail.width ?_
  rw [member]
  exact ⟨ans.definite,ans.yes,ans.no,ans.unknown⟩

end RegexRel.SourceMatch.Trust.Match42
