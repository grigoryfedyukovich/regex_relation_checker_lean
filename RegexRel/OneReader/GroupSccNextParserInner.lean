import RegexRel.OneReader.GroupSccNextAnchorProjectExact
import RegexRel.OneReader.ParserAtomNextSccClosed
import RegexRel.OneReader.ParserInnerProof

namespace RegexRel.OneReader.ParserOuter
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open ParserGroup (modelValue Owner)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def rawParserValue : ParserSites.Result Parsed → Val
  | .ok x => okVal (modelValue x.expr)
  | .error f => errVal (Brace.rawError f.report)

def rankedAlt (img : Array String) (policy : Policy)
    (schedule : ParserGroup.SccBudgetSchedule) (depth : Nat) : AltCall :=
  ParserGroup.checkedScc img policy.maxRepeat schedule depth .alt

theorem trailingRaw (input : String) (x : Parsed) (e : Entry)
    (read : peek input x.next = some e) :
    rawParserValue (ParserSites.complete input x) = errVal (unexpectedError e.offset e.character) := by
  have atStart := (bump_success input x.next e read).2.2.1
  have atStop := (bump_success input x.next e read).2.2.2.1
  simp [rawParserValue,ParserSites.complete,nextChar,read,ParserSites.bad,Brace.rawError,
    Decimal.syntaxValue,FrontendErrors.error,MatchCLI.place,sourceSpan,←atStart,atStop,
    unexpectedError,unexpectedMessage]

theorem anchorRaw (x : Parsed) (e : RustParserAnchors.AnchorError)
    (bad : RustParserAnchors.validateAnchors x.expr = some e) :
    AnchorReader.readResult (some e) = rawParserValue (ParserSites.anchor x) := by
  rw [ParserSites.anchor,bad]
  cases e with
  | mk kind sp =>
    cases kind <;> rfl

/-- Whole actual parse_inner. The recursive call is the rank-proved actual
SCC over the pinned code, and the actual returned AST feeds the executable
projection and anchor bodies. Every grammar, trailing-input, anchor, and
success branch compares to independent ParserSites.parse. The width
premise is the machine index-domain bound required by the anchor loop. -/
theorem rankedInner_exact {img : Array String}
    (innerReady : innerGate img = true) (sccReady : ParserGroup.sccCheck img = true)
    (outerOK : AnchorReader.validateCheck img = true) (innerOK : AnchorReader.nestedCheck img = true)
    (newOK : FrontendErrors.newCheck img = true) (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String)
    (a b : Val) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    (width : ∀ x, (ParserSites.layer policy input (6*(input.toList.length+1))).alt 0 = .ok x →
      AnchorReader.topWidth x.expr) :
    let cfg := ParserAtomLeaves.leafCfg policy.alphabet a b (.nat policy.maxRepeat) policy.dotMatchesNewline rest
    ∃ schedule projectFuel anchorBlocks anchorDepth innerFuel, ∀ extra,
      innerValue img (innerFuel+extra)
        (rankedAlt img policy schedule (4*input.toList.length+5))
        (runAnchorValue img projectFuel anchorBlocks anchorDepth) input cfg =
      some (rawParserValue (ParserSites.parse policy input)) := by
  let cfg := ParserAtomLeaves.leafCfg policy.alphabet a b (.nat policy.maxRepeat) policy.dotMatchesNewline rest
  let fuel := 6*(input.toList.length+1)
  let depth := 4*input.toList.length+5
  obtain ⟨schedule,ranked⟩ := ParserGroup.sccRanked_checked_leafCfg sccReady policy word input a b (.nat policy.maxRepeat) rest len scalarFits bytes
  let alt := rankedAlt img policy schedule depth
  have answer : ParserGroup.SccModelCall input cfg ((ParserSites.layer policy input fuel).alt 0)
      (alt (initialOwner input cfg)) :=
    ranked .alt 0 (by omega) fuel (by dsimp [fuel]; omega)
  have gates := innerReady
  simp only [innerGate,Bool.and_eq_true] at gates
  have peekOK := gates.1.1.1.2
  have old : ParserSites.parse policy input =
      ((ParserSites.layer policy input fuel).alt 0 >>= ParserSites.complete input) >>= ParserSites.anchor := rfl
  cases grammar : (ParserSites.layer policy input fuel).alt 0 with
  | error fault =>
    simp only [grammar,ParserGroup.SccModelCall] at answer
    obtain ⟨stop,bound,call⟩ := answer
    let anchor := runAnchorValue img 0 0 0
    obtain ⟨blocks,ran⟩ := (inner_branches innerReady input cfg alt anchor (Owner input stop cfg)
      (Brace.rawError fault.report) false call).1 rfl
    refine ⟨schedule,0,0,0,blocks,fun extra => ?_⟩
    simpa [innerValue,alt,anchor,old,grammar,bind,Except.bind,rawParserValue] using congrArg (Option.map Prod.fst) (ran extra)
  | ok x =>
    simp only [grammar,ParserGroup.SccModelCall] at answer
    have progress : RustParserRecursive.alternating policy input fuel 0 = .ok x := by
      rw [←(ParserSites.layer_eq policy input fuel).2.2.2 0,grammar]; rfl
    have bounded := ((RustParserRecursive.phases_progress policy input fuel).2.2.2 0 x (by omega) progress).2.1
    let next := Owner input x.next cfg
    have read := peekValue_exact peekOK input x.next cfg len (by omega)
    change peekValue img next = some (Cursor.result (peek input x.next)) at read
    cases trailing : peek input x.next with
    | some e =>
      rw [trailing] at read
      have extent := (bump_success input x.next e trailing).2.2.2.1
      have safe : e.offset+e.character.utf8Size < 2^64 := by
        rw [←extent]; exact lt_of_le_of_lt (offset_bounded input _) bytes
      let anchor := runAnchorValue img 0 0 0
      obtain ⟨blocks,ran⟩ := (inner_branches innerReady input cfg alt anchor next
        (modelValue x.expr) true answer).2.1 rfl e.offset e.character read safe
      have model : rawParserValue (ParserSites.parse policy input) = errVal (unexpectedError e.offset e.character) := by
        rw [old,grammar]
        simpa [bind,Except.bind,ParserSites.complete,nextChar,trailing] using trailingRaw input x e trailing
      refine ⟨schedule,0,0,0,blocks,fun extra => ?_⟩
      simpa [innerValue,alt,anchor,model] using congrArg (Option.map Prod.fst) (ran extra)
    | none =>
      rw [trailing] at read
      let pf := sizeOf x.expr
      let ab := 10*sizeOf x.expr+11
      let ad := sizeOf x.expr
      let anchor := runAnchorValue img pf ab ad
      have checked := runAnchorValue_exact outerOK innerOK newOK unsupportedOK x.expr (width x grammar)
      change anchor (modelValue x.expr) = some (AnchorReader.readResult (RustParserAnchors.validateAnchors x.expr)) at checked
      have model : ParserSites.parse policy input = ParserSites.anchor x := by
        simp [old,grammar,bind,Except.bind,ParserSites.complete,nextChar,trailing]
      cases valid : RustParserAnchors.validateAnchors x.expr with
      | none =>
        rw [valid] at checked
        obtain ⟨blocks,ran⟩ := (inner_branches innerReady input cfg alt anchor next
          (modelValue x.expr) true answer).2.2 rfl read true unit checked
        refine ⟨schedule,pf,ab,ad,blocks,fun extra => ?_⟩
        simpa [innerValue,alt,anchor,model,ParserSites.anchor,valid,rawParserValue] using congrArg (Option.map Prod.fst) (ran extra)
      | some failure =>
        rw [valid,anchorRaw x failure valid] at checked
        cases rejected : ParserSites.anchor x with
        | ok y => simp [ParserSites.anchor,valid] at rejected
        | error f =>
          rw [rejected,rawParserValue] at checked
          obtain ⟨blocks,ran⟩ := (inner_branches innerReady input cfg alt anchor next
            (modelValue x.expr) true answer).2.2 rfl read false (Brace.rawError f.report) checked
          refine ⟨schedule,pf,ab,ad,blocks,fun extra => ?_⟩
          simpa [innerValue,alt,anchor,model,rejected,rawParserValue] using congrArg (Option.map Prod.fst) (ran extra)

end RegexRel.OneReader.ParserOuter
