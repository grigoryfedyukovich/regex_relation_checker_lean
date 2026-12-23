module
public import RegexRel.SourceMatch.Trust.SiteGrammar
public import RegexRel.SourceMatch.Trust.FrameMatch

/-! The allocation and return decoders share the same parser image.
A refusal bypasses analysis, including compilation and reporting. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.SiteMatch
open PublicMatchExecution (ImageText)
open ParserAllocation (Site)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open ClassLiveReceipt (Receipt)
open ParserClassTimeline (Cut denied)
variable {files : PublicPin.Files}

structure Certificate (files : PublicPin.Files) where
  frame : FrameMatch.Certificate files
  sites : ParserAllocation.decode (ImageText frame.base.base.charset) = true
  unions : ClassAllocation.decode (ImageText frame.base.base.charset) = true
  operands : ClassAllocationPrefix.decode (ImageText frame.base.base.charset) = true
  publication : ClassPublicationTimeline.decode (ImageText frame.base.base.charset) = true

def Certificate.parser (c : Certificate files) : ParserClassTimeline.Certificate files :=
  ⟨⟨⟨c.frame.base.base,c.sites⟩,c.unions,c.operands⟩,c.publication⟩

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let frame ← FrameMatch.certify files
  let mir := ImageText frame.base.base.charset
  if h : ParserAllocation.decode mir = true then
    if u : ClassAllocation.decode mir = true then
      if v : ClassAllocationPrefix.decode mir = true then
        if w : ClassPublicationTimeline.decode mir = true then
          some ⟨frame,h,u,v,w⟩
        else none
      else none
    else none
  else none

def reference (c : Certificate files) (bytes : Nat) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) : List Cut :=
  let im := ParserClassAllocation.classImage c.parser.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  ParserClassTimeline.cuts im cfg s bytes
    (ParserClassTimeline.grammar c.frame.base.base.recursive im defaultAddress cfg.policy s)

def run (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (continueWith : SiteSteps.Answer → Receipt α) :
    Receipt α :=
  (SiteSteps.enter c.parser limits bytes cfg text w).bind continueWith

theorem refusal (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (op : Cut)
    (failed : (reference c bytes cfg text w).find? (denied limits bytes) = some op) :
    ∃ paid rest, reference c bytes cfg text w = paid ++ op :: rest ∧
      (∀ x ∈ paid, denied limits bytes x = false) ∧ denied limits bytes op = true ∧
      ∀ (k : SiteSteps.Answer → Receipt α), run c limits bytes cfg text w k = ⟨paid,.error op⟩ := by
  let paid := (reference c bytes cfg text w).takeWhile fun x => !denied limits bytes x
  have stop : SiteSteps.enter c.parser limits bytes cfg text w = ⟨paid,.error op⟩ := by
    rw [SiteSteps.enter_exact]
    exact ClassLiveReceipt.follow_refusal _ _ _ failed _
  have ran : ParserClassTimeline.run c.parser limits bytes cfg text = some ⟨.error op,paid⟩ := by
    rw [← SiteSteps.run_exact,SiteSteps.run,dite_eq_left w,stop]
    rfl
  obtain ⟨rest,split,bad,passed⟩ := ParserClassTimeline.run_first_refusal c.parser limits bytes cfg text w op paid ran
  exact ⟨paid,rest,split,passed,bad,fun k => by rw [run,stop]; rfl⟩

end RegexRel.SourceMatch.Trust.SiteMatch
