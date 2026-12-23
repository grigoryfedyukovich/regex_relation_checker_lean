module

public import RegexRel.SourceMatch.Trust.NestedRoot
public import RegexRel.SourceMatch.Trust.BranchCallIdentity
public import RegexRel.SourceMatch.Trust.NestedMatch


/-! The top-level caller consumes the grammar result. On failure it
distinguishes a failed child from a tree rejected by the trailing-input
or anchor check. Hint replacement is recorded after the parser exits. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedOwnership

open NestedFrames (Answer Trace Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open RustParserRecursive (Parsed)

open MatchRelA4Unsupported (FrontendError)
variable {mir : String} {files : PublicPin.Files}

inductive RootExit : Answer → ParserCleanup.Result Parsed → Prop
  | child (e : FrontendError) : RootExit (.error e) ⟨.error e,[(23,3)]⟩
  | late (tree : Parsed) (e : FrontendError) :
      RootExit (.ok tree) ⟨.error e,[(22,4),(23,3)]⟩
  | success (tree : Parsed) : RootExit (.ok tree) ⟨.ok tree,[(20,3)]⟩

theorem root_exit {p : ParserReleases.Program} (checked : ParserReleases.decode mir = some p)
    (im : ParserFrames.Image mir) (s : ClassRoute.Ready) (answer : Answer)
    (root : ParserCleanup.Result Parsed)
    (ran : LeafRootDiagnostics.finish p im s answer = some root) : RootExit answer root := by
  rw [LeafRootDiagnostics.finish_exact,(ParserReleases.decode_exact checked).1,
    RecursiveFrames.outer_steps,RecursiveCleanup.finish.eq_def] at ran
  cases answer with
  | error e =>
    dsimp only [Except.map] at ran
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ran
    rw [ParserCleanup.grammar_failure] at last
    cases last
    exact .child _
  | ok tree =>
    dsimp only [Except.map] at ran
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨trailing,_,step⟩ := Option.bind_eq_some_iff.mp next
    split at step
    · obtain ⟨e,_,diagnostic⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp diagnostic
      rw [ParserCleanup.parsed_failure] at last
      cases last
      exact .late _ _
    · split at step
      · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp step
        rw [ParserCleanup.success] at last
        cases last
        exact .success _
      · obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp step
        rw [ParserCleanup.parsed_failure] at last
        cases last
        exact .late _ _
    · contradiction

inductive HintChange : Answer → Answer → List (Option String) → Prop
  | success (t : Parsed) : HintChange (.ok t) (.ok t) []
  | keep (e : FrontendError) (h : String) (hadHint : e.hint = some h) :
      HintChange (.error e) (.error e) []
  | install (e : FrontendError) (missing : e.hint = none) :
      HintChange (.error e) (.error {e with hint := some HintOwnership.pinned.hint}) [none]

theorem attach (hint : HintOwnership.Certificate mir) (log : Trace)
    (root : ParserCleanup.Result Parsed) (r : Receipt)
    (ran : NestedFrames.complete hint log (some root) = some r) :
    log = ⟨r.frame.nested,r.events⟩ ∧ root.drops = r.frame.outer.drops ∧
      HintChange root.output r.frame.outer.output r.frame.hints := by
  cases root with
  | mk output drops =>
    simp only [NestedFrames.complete,RecursiveFrames.attach,Bind.bind,Option.bind_some] at ran
    cases output with
    | ok t =>
      cases ran
      exact ⟨rfl,rfl,.success t⟩
    | error e =>
      rw [Option.some.inj (hint.decoded.symm.trans HintOwnership.pinned_read)] at ran
      cases h : e.hint with
      | none =>
        simp only [HintOwnership.replaced_empty_slot e h,Option.bind_some] at ran
        cases ran
        exact ⟨rfl,rfl,.install e h⟩
      | some explicitText =>
        simp only [HintOwnership.retained_explicit_hint e explicitText h,Option.bind_some] at ran
        cases ran
        exact ⟨rfl,rfl,.keep e explicitText h⟩

def boot (c : FrameMatch.Certificate files) (text : String) (width : text.utf8ByteSize < 2^64) :=
  ClassRoute.boot (FrameMatch.image c).base.charset.norm.classes.sh.esc.cls text width

def executed (c : FrameMatch.Certificate files) (cfg : NativeConfig) (s : ClassRoute.Ready) :=
  let im := FrameMatch.image c
  let cl := PublicMatchExecution.parser c.base.base
  NativeQuantFuel.grammar (NativeQuantSpan.checked im (ForwardMatch.library_image c.base))
    NestedFuel.empty c.exits im cfg.policy (NestedFuel.bracket c.exits im cl cfg.policy) s

/-- Extract the actual result before any default hint. The full grammar
history and the finished root belong to the same call. -/
theorem reached (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (r : Receipt)
    (ran : NestedMatch.entry c cfg text = some r) :
    let s := boot c text width
    ∃ answer root, executed c cfg s = some (answer,⟨r.frame.nested,r.events⟩) ∧
      LeafRootDiagnostics.finish c.exits (FrameMatch.image c) s answer = some root ∧
      RootExit answer root ∧ root.drops = r.frame.outer.drops ∧
      HintChange root.output r.frame.outer.output r.frame.hints := by
  rw [NestedMatch.entry,NativeQuantFuel.parse,dite_eq_left width] at ran
  dsimp only at ran
  obtain ⟨⟨answer,log⟩,inner,complete⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at complete
  obtain ⟨root,final,_⟩ := Option.bind_eq_some_iff.mp complete
  rw [final] at complete
  obtain ⟨same,drops,hints⟩ := attach _ _ _ _ complete
  rw [same] at inner
  exact ⟨answer,root,inner,final,root_exit c.decoded _ _ _ _ final,drops,hints⟩

theorem entry_projection (c : FrameMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    ∃ r, NestedMatch.entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text ∧
      PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit
        (PublicMatchExecution.parser c.base.base) cfg text = some r.visible := by
  obtain ⟨r,ran,answer⟩ := NestedMatch.entered c cfg text width
  have previous := NestedMatch.parser_exact c cfg text
  rw [ran,Option.map_some,HintOwnership.parse_exact] at previous
  exact ⟨r,ran,answer,previous.symm⟩

open ReleaseOrigins (Mark)

structure Cleanup (r : Receipt) : Prop where
  aligned : NestedLedger.Aligned ⟨r.frame.nested,r.events⟩
  reachable : BranchTrace.CleanTrace ⟨r.frame.nested,r.events⟩
  uniqueCalls : (ReleaseOrigins.keys r.frame.nested).Nodup
  uniqueSlots : ((ReleaseOrigins.all r.frame).map Mark.slot).Nodup
  outerOnly : ((ReleaseOrigins.all r.frame).filter (fun m => m.1.root)).map Prod.snd =
    r.frame.outer.drops
  chronology : (ReleaseOrigins.all r.frame).map Prod.snd =
    (r.events.map NestedLedger.op).filterMap NestedLedger.released ++ r.frame.outer.drops

theorem cleanup (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (r : Receipt)
    (ran : NestedMatch.entry c cfg text = some r) : Cleanup r := by
  obtain ⟨answer,root,inner,_,step,drops,_⟩ := reached c cfg text width r ran
  have outer : (r.frame.outer.drops.map Prod.snd).Nodup := by
    rw [← drops]
    cases step <;> simp
  have aligned := NestedLedger.aligned c cfg text ran
  have material := aligned.exact
  let im := FrameMatch.image c
  let cl := PublicMatchExecution.parser c.base.base
  have start : (boot c text width).state.pos = 0 := by
    unfold boot
    rw [ClassRoute.boot_exact]
    rfl
  have region := (BranchReachability.native_region
    (NativeQuantSpan.checked im (ForwardMatch.library_image c.base)) c.decoded im cl rfl cfg.policy
    (boot c text width) start answer _ inner).1
  have clean := region.clean
  have identity := region.once
  refine ⟨aligned,clean,identity,ReleaseOrigins.once _ identity material.2 outer,
    ReleaseOrigins.root_filter _,?_⟩
  rw [ReleaseOrigins.complete_order]
  exact congrArg (· ++ r.frame.outer.drops) material.1

theorem entry (c : FrameMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    ∃ r, NestedMatch.entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text ∧
      Cleanup r ∧
      PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit
        (PublicMatchExecution.parser c.base.base) cfg text = some r.visible := by
  obtain ⟨r,ran,answer⟩ := NestedMatch.entered c cfg text width
  have previous := NestedMatch.parser_exact c cfg text
  rw [ran,Option.map_some,HintOwnership.parse_exact] at previous
  exact ⟨r,ran,answer,cleanup c cfg text width r ran,previous.symm⟩

end RegexRel.SourceMatch.Trust.NestedOwnership
