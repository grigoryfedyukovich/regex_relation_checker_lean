module

public import RegexRel.SourceMatch.Trust.LabelPublicMatch
public import RegexRel.SourceMatch.Trust.ParserClassTimeline

/-! The recursive parser's class-allocation chronology gates the public
packed Match route. Both certificates share the same checked parser and
captured MIR. Refusal is observable before arena preparation or analysis. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MeteredLabelMatch

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open ParserClassTimeline (Cut)
open MatchRelB2MirEndpoint (defaultAddress)

structure Certificate (files : PublicPin.Files) where
  matcher : LabelPublicMatch.Certificate files
  allocation : ParserAllocation.decode (LabelPublicMatch.ImageText matcher.base) = true
  unions : ClassAllocation.decode (LabelPublicMatch.ImageText matcher.base) = true
  operands : ClassAllocationPrefix.decode (LabelPublicMatch.ImageText matcher.base) = true
  publication : ClassPublicationTimeline.decode (LabelPublicMatch.ImageText matcher.base) = true

def Certificate.parser (c : Certificate files) : ParserClassTimeline.Certificate files :=
  ⟨⟨⟨c.matcher.base.base,c.allocation⟩,c.unions,c.operands⟩,c.publication⟩

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let matcher ← LabelPublicMatch.certify files
  let mir := LabelPublicMatch.ImageText matcher.base
  if allocation : ParserAllocation.decode mir = true then
    if unions : ClassAllocation.decode mir = true then
      if operands : ClassAllocationPrefix.decode mir = true then
        if publication : ClassPublicationTimeline.decode mir = true then
          return ⟨matcher,allocation,unions,operands,publication⟩
        else none
      else none
    else none
  else none

def cursor (c : Certificate files) (pattern : String) (width : pattern.utf8ByteSize < 2^64) :
    ClassRoute.Ready :=
  ClassRoute.boot (ParserClassAllocation.classImage c.parser.base).base.base.norm.classes.sh.esc.cls
    pattern width

def grammar (c : Certificate files) (cfg : NativeConfig) (state : ClassRoute.Ready) :
    RecursiveCleanup.Run RustParserRecursive.Parsed :=
  ParserClassTimeline.grammar c.parser.base.base.base.recursive
    (ParserClassAllocation.classImage c.parser.base) defaultAddress cfg.policy state

def requests (c : Certificate files) (cfg : NativeConfig) (state : ClassRoute.Ready)
    (classBytes : Nat) (parsed : RecursiveCleanup.Run RustParserRecursive.Parsed) : List Cut :=
  ParserClassTimeline.cuts (ParserClassAllocation.classImage c.parser.base) cfg state classBytes parsed

/-- Consume the measured grammar's parser result. The baseline execution
provides the original recursive cleanup observation for the public trace. -/
def finish (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (state : ClassRoute.Ready)
    (parsed : RecursiveCleanup.Run RustParserRecursive.Parsed) : Option PublicMatchExecution.Result := do
  let root := c.parser.base.base.base
  let im := ParserClassAllocation.classImage c.parser.base
  let prepared ← ParserClassTimeline.finish root.parserExit im state parsed.output
  let original ← PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern
  match prepared.output with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,prepared.drops,original.events,none⟩
  | .ok tree =>
    let g ← ArrayPublicMatch.build c.matcher.base rs tree
    let a ← LabelPublicMatch.analyze c.matcher rs time cfg g input
    let output ← ArrayPublicMatch.finish c.matcher.base.base.analyzerExit tree g a.report a.validation
    return ⟨output,prepared.drops,original.events,some a⟩

theorem finish_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) (width : pattern.utf8ByteSize < 2^64) :
    let state := cursor c pattern width
    finish c rs time cfg pattern input state (grammar c cfg state) =
      LabelPublicMatch.run c.matcher rs time cfg pattern input := by
  simp only [finish, cursor, grammar, ParserClassTimeline.finish_exact _ _ _
    c.parser.base.base.base.recursiveChecked cfg pattern width, LabelPublicMatch.run, ArrayPublicMatch.prepare]
  simp only [Certificate.parser, ParserClassAllocation.classImage]
  cases parsed : PublicMatchExecution.parse c.matcher.base.base.recursive
      c.matcher.base.base.parserExit (PublicMatchExecution.parser c.matcher.base.base) cfg pattern with
  | none => rfl
  | some out =>
    cases returned : out.result.output with
    | error e => simp [returned, Bind.bind]
    | ok tree =>
      simp only [returned, Bind.bind, Option.bind_some, Option.map_some]
      cases ArrayPublicMatch.build c.matcher.base rs tree <;> rfl

structure Receipt where
  output : Except Cut PublicMatchExecution.Result
  admitted : List Cut

def run (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    Option Receipt := do
  if width : pattern.utf8ByteSize < 2^64 then
    let state := cursor c pattern width
    let parsed := grammar c cfg state
    let trace := requests c cfg state classBytes parsed
    let denied := ParserClassTimeline.denied limits classBytes
    match trace.find? denied with
    | some refused => return ⟨.error refused, trace.takeWhile (fun cut => !denied cut)⟩
    | none =>
      let result ← finish c rs time cfg pattern input state parsed
      return ⟨.ok result,trace⟩
  else none

theorem returned (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (width : pattern.utf8ByteSize < 2^64) {result : PublicMatchExecution.Result} {trace : List Cut} :
    run c limits classBytes rs time cfg pattern input = some ⟨.ok result,trace⟩ ↔
      LabelPublicMatch.run c.matcher rs time cfg pattern input = some result ∧
      trace = requests c cfg (cursor c pattern width) classBytes (grammar c cfg (cursor c pattern width)) ∧
      (∀ cut ∈ trace, ParserClassTimeline.denied limits classBytes cut = false) := by
  rw [run, dite_eq_left width]
  simp only [finish_exact c rs time cfg pattern input width]
  let all := requests c cfg (cursor c pattern width) classBytes (grammar c cfg (cursor c pattern width))
  let denied := ParserClassTimeline.denied limits classBytes
  change (match all.find? denied with
    | some refused => some (Receipt.mk (.error refused) (all.takeWhile (fun cut => !denied cut)))
    | none => (LabelPublicMatch.run c.matcher rs time cfg pattern input).bind (fun r => some (Receipt.mk (.ok r) all))) = _ ↔ _
  cases outcome : all.find? denied with
  | some refused =>
    constructor
    · intro no; cases no
    · rintro ⟨_,rfl,passes⟩
      have missing : all.find? denied = none :=
        List.find?_eq_none.mpr (fun cut mem => Bool.eq_false_iff.mp (passes cut mem))
      rw [outcome] at missing
      contradiction
  | none =>
    have passes : ∀ cut ∈ all, denied cut = false := fun cut mem =>
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp outcome cut mem)
    constructor
    · intro output
      obtain ⟨out, computed, exactOutput⟩ := Option.bind_eq_some_iff.mp output
      have same := Option.some.inj exactOutput
      have value := Except.ok.inj (congrArg Receipt.output same)
      have chronology : trace = all := (congrArg Receipt.admitted same).symm
      exact ⟨value ▸ computed, chronology, chronology.symm ▸ passes⟩
    · rintro ⟨computed,rfl,_⟩
      rw [computed, Option.bind_some]

theorem first_refusal (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (width : pattern.utf8ByteSize < 2^64) {cut : Cut} {trace : List Cut}
    (refused : run c limits classBytes rs time cfg pattern input = some ⟨.error cut,trace⟩) :
    ∃ after, requests c cfg (cursor c pattern width) classBytes (grammar c cfg (cursor c pattern width)) = trace ++ cut :: after ∧
      ParserClassTimeline.denied limits classBytes cut = true ∧
      (∀ before ∈ trace, ParserClassTimeline.denied limits classBytes before = false) := by
  rw [run, dite_eq_left width] at refused
  simp only [finish_exact c rs time cfg pattern input width] at refused
  let all := requests c cfg (cursor c pattern width) classBytes (grammar c cfg (cursor c pattern width))
  let denied := ParserClassTimeline.denied limits classBytes
  change (match all.find? denied with
    | some refused => some (Receipt.mk (.error refused) (all.takeWhile (fun cut => !denied cut)))
    | none => (LabelPublicMatch.run c.matcher rs time cfg pattern input).bind (fun r => some (Receipt.mk (.ok r) all))) = _
    at refused
  cases outcome : all.find? denied with
  | some found =>
    rw [outcome] at refused
    cases refused
    obtain ⟨failed,before,after,split,passed⟩ := List.find?_eq_some_iff_append.mp outcome
    have taken : all.takeWhile (fun item => !denied item) = before := by
      rw [split]
      clear outcome split
      induction before with
      | nil => simp [failed]
      | cons item tail ih =>
        have ok := passed item List.mem_cons_self
        have tailOk := fun req mem => passed req (List.mem_cons_of_mem _ mem)
        simp [ok, ih tailOk]
    refine ⟨after, by rw [taken]; exact split, failed, ?_⟩
    rw [taken]
    intro item member
    simpa only [Bool.not_eq_true'] using passed item member
  | none =>
    rw [outcome] at refused
    obtain ⟨out, computed, exactOutput⟩ := Option.bind_eq_some_iff.mp refused
    cases exactOutput

theorem complete (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (domain : Public.Domain rs time cfg pattern input) (width : pattern.utf8ByteSize < 2^64)
    (ok : run c limits classBytes rs time cfg pattern input = some ⟨.ok result,trace⟩) :
    Public.Result files.nfa rs time cfg pattern input (some result.output) := by
  have performed := ((returned c limits classBytes rs time cfg pattern input width).mp ok).1
  have proven := LabelPublicMatch.complete c.matcher domain
  rwa [LabelPublicMatch.execute, performed] at proven

end RegexRel.SourceMatch.Trust.MeteredLabelMatch
