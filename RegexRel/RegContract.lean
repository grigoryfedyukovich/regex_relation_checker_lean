module

public import RegexRel.RegExecution

@[expose] public section
namespace RegexRel.RegContract

open MirLocals MirLoop MirCost MirContract
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)
open AnalysisGateway (project)
open SlicePublic (Fits)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1200000 in
/-- Kernel equality of the complete listings produced by the two grammars. -/
theorem same_listing : RegSyntax.listing = MirBlocks.listing := by decide +kernel

theorem gates (text : String) :
    RegSyntax.load text = some RegSyntax.original ↔
      MirBlocks.load text = some MirBlocks.original := by
  rw [RegSyntax.accepted,MirBlocks.load_iff,same_listing]
  simp

def interpretListing (text : String) (c : Context) : Option Raw :=
  (RegSyntax.load text).bind fun p => RegExecution.execute (RegSyntax.lower p) c

theorem mismatch {text : String} (diff : text ≠ MirBlocks.listing) (c : Context) :
    interpretListing text c = none := by
  have ne : text ≠ RegSyntax.listing := fun h => diff (h.trans same_listing)
  rw [interpretListing,RegSyntax.load,ite_eq_right ne]
  rfl

theorem agreement {text : String} (image : text = MirBlocks.listing)
    {c : Context} {r : Report} (fits : c.subject.length ≤ maxWord)
    (ran : SliceBackend.backend SliceReplay.original c.debug c.g c.slots c.cap c.deadline
      (ms c) c.subject = some r) :
    interpretListing text c = some (expected c r) := by
  have ok := (gates text).mpr ((MirBlocks.load_iff _ _).mpr ⟨image,rfl⟩)
  rw [interpretListing,ok,Option.bind_some]
  exact RegExecution.complete fits ran

theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (nanos : Nat → Nat) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr)
    (fits : s.length ≤ maxWord) :
    ∃ g start keys r xs,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      (let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
       let o := project g.states.length cap d s r
       interpretListing text c = some (expected c r) ∧
       Exact r xs ∧ MirContract.execute text c (cost r) = some (xs,halt (expected c r)) ∧
       (∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r)) ∧
       AnalysisContract.check (extract cs ns a t) debug policy resources pattern s cap d (clock nanos) =
         .ok (some (.returned "in_process_automata" o)) ∧
       Earliest cap d 0 (tests (clock nanos) 0 {start} keys.tail)
         r.position.cursor (AnalysisExecute.reason r.stop) ∧
       MatchExactAdmission.Charges s.length r ∧
       o.visited = (expected c r).visited ∧ o.generated = (expected c r).generated ∧
       (o.witness = some ⟨s,"in_language",s.length⟩ ↔ (expected c r).witness = some s) ∧
       AnalysisContract.Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos))) := by
  obtain ⟨g,start,keys,r,built,first,route,ran,_,reported,earliest,charges,_,_,_,_,_,answers⟩ :=
    AnalysisContract.contract cs ns a t ok debug policy resources pattern s cap d (clock nanos)
      out sameWord positiveWord repeatFits parsed room
  let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
  obtain ⟨xs,counts,driven,all⟩ := unique_execution (c := c) image fits ran
  obtain ⟨vis,gen,wit,_⟩ := AnalysisDispatch.projection g.states.length cap d s r
  have raw := MirEntry.output c r (s.length - r.polls)
  exact ⟨g,start,keys,r,xs,built,first,route,agreement (c := c) image fits ran,counts,driven,all,reported,earliest,charges,
    vis,gen,wit.trans raw.2.2.2.2.1.symm,answers⟩

end RegexRel.RegContract
