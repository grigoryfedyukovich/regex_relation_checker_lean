module
public import RegexRel.SourceMatch.Trust.JournalLayer
public import RegexRel.SourceMatch.Trust.ScopedMatch

/-! A journaled preflight with the same public report as the admitted
scoped run. The error path retains its exact operation and paid prefix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalMatch
open Journal (Receipt Halt)
open SiteMatch (Certificate reference)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PublicMatchExecution (Result)
open ParserClassTimeline (Cut denied)
open ParserAllocation (Site)
variable {files : PublicPin.Files}

def enter (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) : Receipt (Option NestedFrames.Receipt) :=
  JournalLayer.dispatch c limits bytes cfg text width fun _ => .pure (NestedMatch.entry c.frame cfg text)

theorem observed (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    (enter c limits bytes cfg text width).erase =
      ClassLiveReceipt.follow (denied limits bytes) (reference c bytes cfg text width)
        (.pure (NestedMatch.entry c.frame cfg text)) := by
  rw [enter,JournalLayer.dispatched]
  rfl

theorem enter_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    (enter c limits bytes cfg text width).erase = ScopedMatch.enter c limits bytes cfg text width :=
  (observed _ _ _ _ _ _).trans (ScopedMatch.enter_exact _ _ _ _ _ _).symm

def run (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    Receipt (Option Result) :=
  (enter c limits bytes cfg text width).bind fun reading =>
    .pure (NestedMatch.finish c.frame rs time cfg text input (NestedMatch.prepareUsing c.frame rs reading))

theorem run_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (text input : String)
    (width : text.utf8ByteSize < 2^64) :
    (run c limits bytes rs time cfg text input width).erase =
      ScopedMatch.run c limits bytes rs time cfg text input width := by
  simp only [run,Receipt.erase_bind,Receipt.erase_pure,enter_exact,ScopedMatch.run]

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
  obtain ⟨r,out,parsed,eq,ordered,ran,rest⟩ := ScopedMatch.full_return c limits bytes domain width fit
  exact ⟨r,out,Receipt.accepted _ _ _ ((enter_exact _ _ _ _ _ _).trans parsed),
    eq,ordered,Receipt.accepted _ _ _ ((run_exact _ _ _ _ _ _ _ _ _).trans ran),rest⟩

def Stopped (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (paid : List Cut) (f : Halt) : Prop :=
  enter c limits bytes cfg text width = ⟨paid,.error f⟩

theorem first_stop (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    (op : Cut) (failed : (reference c bytes cfg text width).find? (denied limits bytes) = some op) :
    ∃ paid f rest, Stopped c limits bytes cfg text width paid f ∧ f.cut = op ∧
      reference c bytes cfg text width = paid ++ f.cut :: rest ∧
      (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧ denied limits bytes f.cut = true ∧
      (∀ (consume : Option NestedFrames.Receipt → Receipt α),
        (enter c limits bytes cfg text width).bind consume = ⟨paid,.error f⟩) ∧
      (∀ rs time input, run c limits bytes rs time cfg text input width = ⟨paid,.error f⟩) := by
  let paid := (reference c bytes cfg text width).takeWhile (fun x => !denied limits bytes x)
  have projected : (enter c limits bytes cfg text width).erase = ⟨paid,.error op⟩ := by
    rw [observed]
    exact ClassLiveReceipt.follow_refusal _ _ _ failed _
  obtain ⟨f,stopped,rfl⟩ := Receipt.declined _ _ _ projected
  have old : SiteSteps.run c.parser limits bytes cfg text = some ⟨.error f.cut,paid⟩ := by
    rw [SiteSteps.run,dite_eq_left width,SiteSteps.enter_exact]
    erw [ClassLiveReceipt.follow_refusal _ _ _ failed _]
    rfl
  rw [SiteSteps.run_exact] at old
  obtain ⟨rest,split,bad,ok⟩ := ParserClassTimeline.run_first_refusal
    c.parser limits bytes cfg text width f.cut paid old
  exact ⟨paid,f,rest,stopped,rfl,split,ok,bad,fun _ => by rw [stopped]; rfl,
    fun _ _ _ => by rw [run,stopped]; rfl⟩

/-- Derive the machine width from the public domain, and discharge the
admission test internally. Every admitted input has a concrete result.
Every refusal identifies its first failing allocation independently
of the later Match parameters. -/
theorem outcome (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {text input : String}
    (domain : Public.Domain rs time cfg text input) :
    ∃ width : text.utf8ByteSize < 2^64,
      (∃ r result, enter c limits bytes cfg text width =
          ⟨reference c bytes cfg text width,.ok (some r)⟩ ∧
        r.frame.outer.output = Parse.run cfg text ∧ NestedOwnership.Cleanup r ∧
        run c limits bytes rs time cfg text input width =
          ⟨reference c bytes cfg text width,.ok (some result)⟩ ∧
        some result.output = Public.analyze files rs time cfg text input ∧
        Public.Result files.nfa rs time cfg text input (some result.output)) ∨
      (∃ paid f rest, Stopped c limits bytes cfg text width paid f ∧
        reference c bytes cfg text width = paid ++ f.cut :: rest ∧
        (∀ earlier ∈ paid, denied limits bytes earlier = false) ∧
        denied limits bytes f.cut = true ∧
        ∀ other clock word, run c limits bytes other clock cfg text word width =
          ⟨paid,.error f⟩) := by
  have width := domain.parser.bytes.trans_lt (by decide : MatchRelB2MirSafety.sliceLimit < 2^64)
  refine ⟨width,?_⟩
  cases found : (reference c bytes cfg text width).find? (denied limits bytes) with
  | none =>
    obtain ⟨r,res,parsed,eq,cleanup,ran,agrees,publicResult⟩ :=
      full_return c limits bytes domain width found
    obtain ⟨_,delivered⟩ := publicResult.returned
    obtain ⟨value,reading,_⟩ := Option.map_eq_some_iff.mp delivered
    subst res
    exact .inl ⟨r,value,parsed,eq,cleanup,ran,agrees,publicResult⟩
  | some op =>
    obtain ⟨paid,f,rest,stopped,_,split,admitted,failed,_,suppressed⟩ :=
      first_stop (α := Unit) c limits bytes cfg text width op found
    exact .inr ⟨paid,f,rest,stopped,split,admitted,failed,suppressed⟩
end RegexRel.SourceMatch.Trust.JournalMatch
