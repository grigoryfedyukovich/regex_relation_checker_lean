module
public import RegexRel.SourceMatch.Trust.ScopedLayer
public import RegexRel.SourceMatch.Trust.SiteMatch
public import RegexRel.SourceMatch.Trust.NestedOwnership

/-! A checked Match entry that passes its own parser receipt to the
builder. This regenerated implementation uses a preflight pass before
the native parser and repeats class evaluation on success. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedMatch

open SiteMatch (Certificate reference)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (ImageText Result)
open ClassLiveReceipt (Receipt issue follow)
open ParserClassTimeline (Cut denied)
open ParserAllocation (Site)
open ScopedFrames (Context)
open FrameMatch (image)
open RustParserAnchors (eraseAnchors)
open MatchRelB2MirEndpoint (defaultAddress)
variable {files : PublicPin.Files}
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def context (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (s : ClassRoute.Ready) : Context (ImageText c.frame.base.base.charset) :=
  ⟨⟨ParserClassAllocation.classImage c.parser.base,cfg.policy,s,limits,bytes⟩,
    c.frame.exits,c.frame.decoded,image c.frame,rfl,
    NativeQuantSpan.checked (image c.frame) (ForwardMatch.library_image c.frame.base)⟩

def finish (c : Certificate files) (s : ClassRoute.Ready)
    (out : NestedFrames.Attempt) : Option NestedFrames.Receipt := do
  let (answer,log) ← out
  NestedFrames.complete c.frame.base.hint log
    (LeafRootDiagnostics.finish c.frame.exits (image c.frame) s answer)

def enter (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) : Receipt (Option NestedFrames.Receipt) :=
  issue (denied limits bytes) (.parser ⟨.cursorCollect,text.length⟩) fun _ =>
    let s := ClassRoute.boot (image c.frame).base.charset.norm.classes.sh.esc.cls text width
    (ScopedFrames.grammar ScopedFrames.empty (context c limits bytes cfg s)).bind fun out =>
      .pure (finish c s out)

theorem enter_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    enter c limits bytes cfg text width =
      follow (denied limits bytes) (reference c bytes cfg text width)
        (.pure (NestedMatch.entry c.frame cfg text)) := by
  let s := ClassRoute.boot (image c.frame).base.charset.norm.classes.sh.esc.cls text width
  let k := context c limits bytes cfg s
  have count : s.state.entries.length = text.length := by
    rw [s.entries,Parse.count]
    unfold s
    rw [ClassRoute.boot_exact]
    exact String.length_toList
  have start : k.s.state.pos = 0 := by
    change s.state.pos = 0
    unfold s
    rw [ClassRoute.boot_exact]
    rfl
  rw [enter,reference,NestedMatch.strict,NestedFuel.parse,NestedFuel.parseWith,dite_eq_left width]
  dsimp only
  rw [ScopedFrames.grammar_exact _ k start,ScopedFrames.spec_bind,
    (RecursiveCleanup.decode_exact c.frame.base.base.recursiveChecked).2.1,ParserClassTimeline.cuts]
  erw [count]
  rfl

theorem admitted (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (fit : (reference c bytes cfg text width).find? (denied limits bytes) = none) :
    ∃ r, enter c limits bytes cfg text width =
        ⟨reference c bytes cfg text width,.ok (some r)⟩ ∧
      r.frame.outer.output = Parse.run cfg text ∧ NestedOwnership.Cleanup r ∧
      PublicMatchExecution.parse c.frame.base.base.recursive c.frame.base.base.parserExit
        (PublicMatchExecution.parser c.frame.base.base) cfg text = some r.visible := by
  obtain ⟨r,ran,ok⟩ := NestedOwnership.entry c.frame cfg text width
  refine ⟨r,?_,ok⟩
  rw [enter_exact,ClassLiveReceipt.follow_admission _ _ fit,ran]
  simp only [Receipt.prepend,Receipt.pure,List.append_nil]

def run (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (text input : String)
    (width : text.utf8ByteSize < 2^64) : Receipt (Option Result) :=
  (enter c limits bytes cfg text width).bind fun reading =>
    .pure (NestedMatch.finish c.frame rs time cfg text input
      (NestedMatch.prepareUsing c.frame rs reading))

theorem run_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (text input : String)
    (width : text.utf8ByteSize < 2^64) :
    run c limits bytes rs time cfg text input width =
      follow (denied limits bytes) (reference c bytes cfg text width)
        (.pure (NestedMatch.run c.frame rs time cfg text input)) := by
  rw [run,enter_exact,ClassLiveReceipt.follow_bind]
  rfl

theorem full_return (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (domain : Public.Domain rs time cfg text input) (width : text.utf8ByteSize < 2^64)
    (fit : (reference c bytes cfg text width).find? (denied limits bytes) = none) :
    ∃ r result, enter c limits bytes cfg text width =
        ⟨reference c bytes cfg text width,.ok (some r)⟩ ∧
      r.frame.outer.output = Parse.run cfg text ∧ NestedOwnership.Cleanup r ∧
      run c limits bytes rs time cfg text input width =
        ⟨reference c bytes cfg text width,.ok result⟩ ∧
      result.map Result.output = Public.analyze files rs time cfg text input ∧
      Public.Result files.nfa rs time cfg text input (result.map Result.output) := by
  obtain ⟨r,read,parsed,cleanup,_⟩ := admitted c limits bytes cfg text width fit
  refine ⟨r,_,read,parsed,cleanup,?_,NestedMatch.full_return c.frame domain⟩
  rw [run_exact,ClassLiveReceipt.follow_admission _ _ fit]
  simp only [Receipt.prepend,Receipt.pure,List.append_nil]

theorem first_stop (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (cut : Cut) (failed : (reference c bytes cfg text width).find? (denied limits bytes) = some cut) :
    ∃ paid rest, reference c bytes cfg text width = paid ++ cut :: rest ∧
      (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧ denied limits bytes cut = true ∧
      (∀ (consume : Option NestedFrames.Receipt → Receipt α),
        (enter c limits bytes cfg text width).bind consume = ⟨paid,.error cut⟩) ∧
      (∀ rs time input, run c limits bytes rs time cfg text input width = ⟨paid,.error cut⟩) := by
  let paid := (reference c bytes cfg text width).takeWhile (fun item => !denied limits bytes item)
  have stopped : enter c limits bytes cfg text width = ⟨paid,.error cut⟩ := by
    rw [enter_exact]
    exact ClassLiveReceipt.follow_refusal _ _ _ failed _
  have prior : SiteSteps.run c.parser limits bytes cfg text = some ⟨.error cut,paid⟩ := by
    rw [SiteSteps.run,dite_eq_left width,SiteSteps.enter_exact]
    erw [ClassLiveReceipt.follow_refusal _ _ _ failed _]
    rfl
  rw [SiteSteps.run_exact] at prior
  obtain ⟨rest,split,bad,ok⟩ := ParserClassTimeline.run_first_refusal
    c.parser limits bytes cfg text width cut paid prior
  exact ⟨paid,rest,split,ok,bad,fun k => by rw [stopped]; rfl,
    fun _ _ _ => by rw [run,stopped]; rfl⟩

end RegexRel.SourceMatch.Trust.ScopedMatch
