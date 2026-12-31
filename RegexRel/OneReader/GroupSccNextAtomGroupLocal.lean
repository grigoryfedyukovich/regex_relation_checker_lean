import RegexRel.OneReader.GroupSccNextRank
import RegexRel.OneReader.ParserAtomNextGroupSource

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)
open ParserAtomLeaves
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- The real final scalar cursor of every group-local branch is bounded.
In particular, unsupported prefixes stop after the opening bump, and a
mismatched closer is consumed while missing closers leave the cursor. -/
theorem groupBranchSpec_bounded (input : String) (pos : Nat) (e : Entry)
    (inner : AltAnswer) (inside : pos ≤ input.toList.length)
    (innerBound : inner.next ≤ input.toList.length) :
    (groupBranchSpec inner input pos e).2 ≤ input.toList.length := by
  by_cases pref : ((peek input pos).map fun x => x.character.toNat) = some 63
  · simp only [groupBranchSpec,pref,ite_true]
    split <;> exact inside
  · cases inner with
    | failure raw next => simpa [groupBranchSpec,pref,AltAnswer.next] using innerBound
    | success kind lo hi next =>
      cases h : peek input next with
      | none => simpa [groupBranchSpec,pref,closeSpec,h,AltAnswer.next] using innerBound
      | some closer =>
        have safe := Nat.succ_le_of_lt (bump_success input next closer h).2.1
        simp only [groupBranchSpec,pref,ite_false,closeSpec,h]
        split <;> exact safe

theorem sccAltAnswer_actual (policy : Policy) (input : String) (config : Val) (invoke : Invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length)
    (call : SccModelCall input config ((ParserSites.layer policy input fuel).alt pos)
      (invoke .alt (Owner input pos config))) :
    ∃ errPos,
      let ans := altAnswerOfModel ((ParserSites.layer policy input fuel).alt pos) errPos
      ans.next ≤ input.toList.length ∧
        invoke .alt (Owner input pos config) = some (ans.out,Owner input ans.next config) := by
  cases h : (ParserSites.layer policy input fuel).alt pos with
  | error f =>
    simp only [SccModelCall,h] at call
    obtain ⟨stop,bound,ran⟩ := call
    exact ⟨stop,by simpa [altAnswerOfModel,AltAnswer.out,AltAnswer.next,ClassParser.err] using And.intro bound ran⟩
  | ok x =>
    simp only [SccModelCall,h] at call
    have model : RustParserRecursive.alternating policy input fuel pos = .ok x := by
      rw [←(ParserSites.layer_eq policy input fuel).2.2.2 pos,h]; rfl
    have bound := ((RustParserRecursive.phases_progress policy input fuel).2.2.2 pos x inside model).2.1
    exact ⟨0,by simpa [altAnswerOfModel,AltAnswer.out,AltAnswer.next,ClassParser.ok,modelValue,expr,span,ClassParser.expr,ClassParser.span] using And.intro bound call⟩

/-- Actual captured ordinary-group atom, including prefix, child error,
missing/mismatched closing delimiter, and successful replacement span.
Only the direct alt result one position later is given; it is discharged
by rank induction. All caller and private-owner cursor bounds are proved. -/
theorem sccAtom_groupLocal {img : Array String} (gate : groupCheck img = true)
    (policy : Policy) (input : String) (pos : Nat) (a b c : Val) (rest : List Val)
    (invoke : Invoke) (fuel : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    (e : Entry) (read : peek input pos = some e) (opening : e.character = '(')
    (enough : sccFuel input pos ≤ fuel)
    (child : ∀ innerFuel, pos+1 ≤ input.toList.length → 6*(input.toList.length-(pos+1))+3 ≤ innerFuel →
      SccModelCall input (leafCfg policy.alphabet a b c policy.dotMatchesNewline rest)
        ((ParserSites.layer policy input innerFuel).alt (pos+1))
        (invoke .alt (Owner input (pos+1) (leafCfg policy.alphabet a b c policy.dotMatchesNewline rest)))) :
    ∃ clip classFuel blocks,
      SccModelCall input (leafCfg policy.alphabet a b c policy.dotMatchesNewline rest)
        ((ParserSites.layer policy input fuel).leaf pos)
        (sccAtom img {sccTestBudget with atomClip:=clip,atomClass:=classFuel,atomBlocks:=blocks}
          invoke (Owner input pos (leafCfg policy.alphabet a b c policy.dotMatchesNewline rest))) := by
  have room : pos+1 ≤ input.toList.length := Nat.succ_le_of_lt (bump_success input pos e read).2.1
  have fits : pos < 2^64 := by omega
  let cfg := leafCfg policy.alphabet a b c policy.dotMatchesNewline rest
  cases fuel with
  | zero => simp [sccFuel] at enough
  | succ n =>
    have innerEnough : 6*(input.toList.length-(pos+1))+3 ≤ n := by simp [sccFuel] at enough; omega
    obtain ⟨errPos,bound,call⟩ := sccAltAnswer_actual policy input cfg invoke n (pos+1) room (child n room innerEnough)
    let answer := altAnswerOfModel ((ParserSites.layer policy input n).alt (pos+1)) errPos
    change answer.next ≤ input.toList.length at bound
    change invoke .alt (Owner input (pos+1) cfg) = some (answer.out,Owner input answer.next cfg) at call
    let alt := sccRebaseAlt invoke input cfg
    have altExact : alt (ClassParser.ownerValue input (pos+1)) =
        some (answer.out,ClassParser.ownerValue input answer.next) :=
      sccRebaseAlt_exact invoke input cfg _ _ _ call
    have dispatch : leafTarget e.character = 17 := by rw [opening]; rfl
    obtain ⟨out,stop,clip,classFuel,blocks,spec,ran⟩ :=
      runAtomExact gate input pos policy.alphabet a b c policy.dotMatchesNewline rest alt answer
        len scalarFits fits bytes (fun _ _ _ _ => ⟨altExact,by omega⟩)
    have actual := ran 0
    rw [Nat.add_zero] at actual
    let budget := {sccTestBudget with atomClip:=clip,atomClass:=classFuel,atomBlocks:=blocks}
    have rebased := sccAtom_exact budget invoke input cfg pos stop out actual
    have specEq : groupBranchSpec answer input (pos+1) e = (out,stop) :=
      Option.some.inj (by simpa [atomSpec,read,dispatch] using spec)
    have safe := groupBranchSpec_bounded input (pos+1) e answer room bound
    rw [specEq] at safe
    have model := groupBranchSpecModel input pos e read (ParserSites.layer policy input n).alt errPos
    change atomModelResult (ParserSites.groupAt input (ParserSites.layer policy input n).alt pos)
      (groupBranchSpec answer input (pos+1) e).1 (groupBranchSpec answer input (pos+1) e).2 at model
    rw [specEq] at model
    have old : atomModelResult ((ParserSites.layer policy input (n+1)).leaf pos) out stop := by
      simpa [ParserSites.layer,ParserSites.atomStep,RustParserRecursive.nextChar,read,opening] using model
    refine ⟨clip,classFuel,blocks,?_⟩
    change SccModelCall input cfg ((ParserSites.layer policy input (n+1)).leaf pos)
      (sccAtom img budget invoke (Owner input pos cfg))
    rw [rebased]
    cases result : (ParserSites.layer policy input (n+1)).leaf pos with
    | error f =>
      simp only [result,SccModelCall,atomModelResult] at old ⊢
      exact ⟨stop,safe,by simp [old,ClassParser.err]⟩
    | ok x =>
      simp only [result,SccModelCall,atomModelResult] at old ⊢
      simp [old.1,old.2,ClassParser.ok]

end RegexRel.OneReader.ParserGroup
