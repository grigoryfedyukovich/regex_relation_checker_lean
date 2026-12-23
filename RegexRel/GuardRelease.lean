module
public import RegexRel.Fix04Release
public import RegexRel.SourceMatch.Decision

/-! Current entry points. The historical interfaces are still available for
checking the rebase. Here each Match route returns the first refusal or a
worker result, with arena sizes and the worker deadline computed from inputs.
The allocation fault experiments below use an explicit byte counter. -/
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace RegexRel.SourceMatch.Guarded
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)

variable {cfg : NativeConfig} {text input : String} {time : Public.Time} {p : Ready}

/-- The accepted branch carries its parser result, so no such premise is
needed at a public entry point. -/
theorem match_domain (scope : Scope.Canonical cfg [text,input])
    (clock : time.Valid input.length) (ok : prepare cfg (.empty text) time.measured.buildMs = .ok p) :
    Public.Domain (Size.arena cfg.cap.toNat) time p.worker text input ∧
    RegexSourceLanguage.TextAdmission p.worker.policy text.toList := by
  obtain ⟨r,s,t⟩ := prepare_ok ok
  obtain ⟨_,_,cap,policy,_⟩ := remaining_some t
  cases a : parse cfg text with
  | error => simp [read,a] at r
  | ok tree =>
    have parsed := parse_ok a
    have eq : p.query = .single (.source text tree.expr) := by
      simp [read,a] at r
      exact r.symm
    have n := sizes_ok s (.source text tree.expr) (by simp [eq,RegexScalarCodec.QueryInput.operands])
    obtain ⟨i,hi⟩ := n
    have space := Size.space (tree := tree) hi scope.cap.2
    have small := scope.bytes text (by simp)
    have short := scope.bytes input (by simp)
    have ready : Parse.Ready text := (Parse.ready_iff text).mpr
      ⟨Nat.le_trans small (by decide), (MatchRelB2MirSafety.scalar_count_input text).trans
        (small.trans (by decide))⟩
    have accepted := (RustParserComplete.admitted_iff_success cfg.policy text).mpr
      ⟨tree,(ParserSites.parse_ok ..).mp parsed⟩
    refine ⟨⟨rfl,ready,by omega,?_,clock,?_⟩,by rw [policy]; exact accepted⟩
    · rw [cap]
      have bound := scope.cap.2
      omega
    · intro other h
      rw [policy,parsed] at h
      cases h
      exact space

def OnMatch (cfg : NativeConfig) (text : String) (ms : Nat) (success : NativeConfig → Prop) : Prop :=
  match prepare cfg (.empty text) ms with
  | .error e => FirstOf (order cfg (.empty text) ms) e
  | .ok p => p.worker.deadline.toNat = cfg.deadline.toNat - ms ∧
      p.worker.cap = cfg.cap ∧ p.worker.policy = cfg.policy ∧ success p.worker

theorem on_match (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length)
    {success : NativeConfig → Prop} (step : ∀ worker,
      Public.Domain (Size.arena cfg.cap.toNat) time worker text input →
      RegexSourceLanguage.TextAdmission worker.policy text.toList → success worker) :
    OnMatch cfg text time.measured.buildMs success := by
  unfold OnMatch
  split
  · exact (refusal_first ..).mp (by assumption)
  · rename_i p ok
    obtain ⟨_,d,c,pol,_⟩ := remaining_some (prepare_ok ok).2.2
    obtain ⟨domain,grammar⟩ := match_domain scope clock ok
    exact ⟨d,c,pol,step p.worker domain grammar⟩

/-- The reporting configuration stays with the caller even when a shorter
deadline is installed for worker polls. -/
def restore (cfg : NativeConfig) (wire : MatchRelG3Lift.Wire) : MatchRelG3Lift.Wire :=
  match wire with
  | some (.ok (.inl y),cleanup) => some (.ok (.inl {y with cfg := cfg.settings}),cleanup)
  | other => other

theorem restored {files : NfaPin.Files} {rs : RustNfaArena.Resources}
    {w : NativeConfig} {wire : MatchRelG3Lift.Wire}
    (result : Public.Result files rs time w text input wire)
    (grammar : RegexSourceLanguage.TextAdmission w.policy text.toList) (caller : NativeConfig) :
    ∃ y, restore caller wire = some (.ok (.inl y), [.graph,.expression]) ∧
      y.cfg = caller.settings ∧ Public.Answer (Public.Fit rs time w text input)
        (Public.Member w text input) y := by
  obtain ⟨y,eq,ans⟩ := result.verdict grammar
  rw [eq]
  exact ⟨{y with cfg := caller.settings},rfl,rfl,ans.definite,ans.yes,ans.no,ans.unknown⟩

end RegexRel.SourceMatch.Guarded

namespace RegexRel.MatchRelG3Admitted
open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)

theorem match_release_complete_guarded {files : PublicPin.Files} (c : FrameMatch.Certificate files)
    {cfg : NativeConfig} {time : Public.Time} {pattern input : String}
    (scope : Scope.Canonical cfg [pattern,input]) (clock : time.Valid input.length) :
    (∃ lookup, Fix04.PublicPin.load files = some lookup) ∧
    Guarded.OnMatch cfg pattern time.measured.buildMs (fun w =>
      let rs := Size.arena cfg.cap.toNat
      let wire := NestedMatch.execute c rs time w pattern input
      ∃ y, Guarded.restore cfg wire = some (.ok (.inl y), [.graph,.expression]) ∧
        y.cfg = cfg.settings ∧ Public.Answer (Public.Fit rs time w pattern input)
          (Public.Member w pattern input) y) := by
  refine ⟨FrameMatch.fix04_loaded c,Guarded.on_match scope clock ?_⟩
  intro w h grammar
  exact Guarded.restored (NestedMatch.full_return c h).2 grammar cfg

end RegexRel.MatchRelG3Admitted

namespace RegexRel.SourceMatch.Trust.NestedOwnership
open MatchRelG3RawNfa (NativeConfig)
variable {files : PublicPin.Files}

theorem entry_guarded (c : FrameMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (scope : Scope.Canonical cfg [text]) :
    (∃ lookup, Fix04.PublicPin.load files = some lookup) ∧
    (match Nesting.scan text with
    | .error e => Guarded.parse cfg text = .error e
    | .ok _ => ∃ r, NestedMatch.entry c cfg text = some r ∧
        r.frame.outer.output = Guarded.parse cfg text ∧ Cleanup r ∧
        PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit
          (PublicMatchExecution.parser c.base.base) cfg text = some r.visible) := by
  refine ⟨FrameMatch.fix04_loaded c,?_⟩
  cases s : Nesting.scan text with
  | error e => exact Guarded.nesting_refusal_first cfg text s
  | ok u =>
    cases u
    have width := scope.bytes text (by simp)
    simpa only [Guarded.parse_guarded,s] using entry c cfg text (by omega)

end RegexRel.SourceMatch.Trust.NestedOwnership

namespace RegexRel.SourceMatch.Trust.NestedMatch
open MatchRelG3RawNfa (NativeConfig)
variable {files : PublicPin.Files}

theorem full_return_guarded (c : FrameMatch.Certificate files)
    {time : Public.Time} {cfg : NativeConfig} {pattern input : String}
    (scope : Scope.Canonical cfg [pattern,input]) (clock : time.Valid input.length) :
    (∃ lookup, Fix04.PublicPin.load files = some lookup) ∧
    Guarded.OnMatch cfg pattern time.measured.buildMs (fun worker =>
      let rs := Size.arena cfg.cap.toNat
      execute c rs time worker pattern input = Public.analyze files rs time worker pattern input ∧
      Public.Result files.nfa rs time worker pattern input (execute c rs time worker pattern input)) :=
  ⟨FrameMatch.fix04_loaded c, Guarded.on_match scope clock fun _ domain _ => full_return c domain⟩

end RegexRel.SourceMatch.Trust.NestedMatch

namespace RegexRel.SourceMatch.Trust.LeafReachedParser
open MatchRelG3RawNfa (NativeConfig)
variable {files : PublicPin.Files} {inlineMir : String}

theorem full_return_guarded (c : FrameMatch.Certificate files) (checked : Certificate c inlineMir)
    {time : Public.Time} {cfg : NativeConfig} {pattern input : String}
    (scope : Scope.Canonical cfg [pattern,input]) (clock : time.Valid input.length) :
    (∃ lookup, Fix04.PublicPin.load files = some lookup) ∧
    Guarded.OnMatch cfg pattern time.measured.buildMs (fun w =>
      let rs := Size.arena cfg.cap.toNat
      NestedMatch.execute c rs time w pattern input = Public.analyze files rs time w pattern input ∧
      Public.Result files.nfa rs time w pattern input (NestedMatch.execute c rs time w pattern input) ∧
      ∃ (width : pattern.utf8ByteSize < 2^64) (r : NestedFrames.Receipt),
        NestedMatch.entry c w pattern = some r ∧ r.frame.outer.output = Parse.run w pattern ∧
          Evidence c checked w pattern width r) :=
  ⟨FrameMatch.fix04_loaded c, Guarded.on_match scope clock fun _ domain _ => full_return c checked domain⟩

end RegexRel.SourceMatch.Trust.LeafReachedParser

namespace RegexRel.SourceMatch.Trust.JournalMatch

open Journal (Receipt Halt)
open SiteMatch (Certificate reference)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (Result)
open ParserClassTimeline (Cut denied)
open ParserAllocation (Site)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem outcome_guarded (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (scope : Scope.Canonical cfg [text,input]) (clock : time.Valid input.length) :
    (∃ lookup, Fix04.PublicPin.load files = some lookup) ∧
    Guarded.OnMatch cfg text time.measured.buildMs (fun w =>
      let rs := Size.arena cfg.cap.toNat
      (∃ width : text.utf8ByteSize < 2^64,
        (∃ r result, enter c limits bytes w text width =
            ⟨reference c bytes w text width,.ok (some r)⟩ ∧
          r.frame.outer.output = Parse.run w text ∧ NestedOwnership.Cleanup r ∧
          run c limits bytes rs time w text input width =
            ⟨reference c bytes w text width,.ok (some result)⟩ ∧
          some result.output = Public.analyze files rs time w text input ∧
          Public.Result files.nfa rs time w text input (some result.output)) ∨
        (∃ paid f rest, Stopped c limits bytes w text width paid f ∧
          reference c bytes w text width = paid ++ f.cut :: rest ∧
          (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧
          denied limits bytes f.cut = true ∧
          ∀ other clock word, run c limits bytes other clock w text word width =
            ⟨paid,.error f⟩))) :=
  ⟨FrameMatch.fix04_loaded c.frame,
    Guarded.on_match scope clock fun _ domain _ => outcome c limits bytes domain⟩

end RegexRel.SourceMatch.Trust.JournalMatch

namespace RegexRel.SourceMatch.Trust.OnlinePair

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open NestedOperandStorage (Phase)
open FrontendPrefix (Stop Pair Grammar Certificate)
open NestedParserStorage (denial)
open OperandRefusal (parserCallerOwners)
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open SourceRelation.Checked
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem right_refusal_guarded (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (scope : Scope.Canonical cfg [left,right])
    (rl rr : Resources) (budget bytes n : Nat)
    (a : Parsed) (first : FrontendPrefix.parseOperand budget 0 .leftParse none
      (Grammar d cfg left ((scope.bytes left (by simp)).trans_lt (by decide))) = .ok (a,bytes))
    (second : denial budget ((Grammar d cfg right ((scope.bytes right (by simp)).trans_lt (by decide))).hold bytes).cuts = some n) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    (match Nesting.scan left with
    | .error e => Guarded.parse cfg left = .error e
    | .ok _ => match Nesting.scan right with
      | .error e => Guarded.parse cfg right = .error e
      | .ok _ => (run c d cfg left right rl rr budget =
        some (.error ⟨.rightParse,.parser (.parseRoom n),[(.leftTree,bytes)]⟩))) := by
  refine ⟨FrameMatch.fix04_loaded c,?_⟩
  cases l : Nesting.scan left with
  | error e => exact Guarded.nesting_refusal_first cfg left l
  | ok =>
    cases r : Nesting.scan right with
    | error e => exact Guarded.nesting_refusal_first cfg right r
    | ok =>
      exact right_refusal c d cfg left right
        ((scope.bytes left (by simp)).trans_lt (by decide))
        ((scope.bytes right (by simp)).trans_lt (by decide)) rl rr budget bytes n a first second

end RegexRel.SourceMatch.Trust.OnlinePair

namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open FrontendPrefix (Certificate Stop)
open CompilerRefusal (Attempt Policy Reason attempts)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open OperandRefusal (Ledger)
open RegexRel.SourceMatch (Guarded)
variable {files : PublicPin.Files}

theorem right_builder_refusal_guarded (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (kind : RustSearchMachine.ProductQuery) (left right : String) (rl rr : Resources) (budget : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg budget 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg budget lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {graph : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a)}
    (built : CompilerPrefix.run a ⟨rl,budget,lbytes+rbytes⟩ = .ok graph)
    {attempt : Attempt (ArenaPlan.reserve b)} {reason : Reason}
    (failed : CompilerPrefix.run b ⟨rr,budget,lbytes+rbytes+resident graph.storage.arena⟩ =
      .error (.refused attempt reason))
    (scope : Scope.Canonical cfg [left,right]) :
    (∃ lookup, RegexRel.SourceMatch.Fix04.PublicPin.load files = some lookup) ∧
    (match Guarded.prepare cfg (.pair kind left right) 0 with
    | .error e => Guarded.FirstOf (Guarded.order cfg (.pair kind left right) 0) e
    | .ok ready => ready.worker.deadline = cfg.deadline ∧
      (let bytes := resident graph.storage.arena
      let p : Policy := ⟨rr,budget,lbytes+rbytes+bytes⟩
      let localOwners := FrontendPrefix.prefixOwners p (.refused attempt reason)
      let graphOwner : Ledger := [(.leftGraph,bytes)]
      let trees : Ledger := [(.rightTree,rbytes),(.leftTree,lbytes)]
      let stop : Stop := ⟨.rightBuild,.builder b p (.refused attempt reason),localOwners ++ graphOwner ++ trees⟩
      OnlinePair.run c d cfg left right rl rr budget = some (.error stop) ∧
      Cut (tree := b) p attempt reason ∧
      rollback stop.owners localOwners = some (graphOwner ++ trees) ∧
      rollback (graphOwner ++ trees) graphOwner = some trees ∧
      rollback trees trees = some [])) := by
  refine ⟨FrameMatch.fix04_loaded c,?_⟩
  split
  · exact (Guarded.refusal_first ..).mp (by assumption)
  · rename_i ready h
    have worker := (Guarded.prepare_ok h).2.2
    have same := Guarded.submillisecond cfg 0 (by decide) scope.deadline.1
    change Guarded.remaining cfg 0 = some cfg at same
    rw [same] at worker
    refine ⟨congrArg NativeConfig.deadline (Option.some.inj worker).symm, ?_⟩
    exact right_builder_refusal c d cfg left right rl rr budget first second built failed

end RegexRel.SourceMatch.Trust.OnlinePairAudit
