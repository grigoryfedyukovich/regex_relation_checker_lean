import RegexRel.OneReader.ParserAtomNextNonGroupSite
import RegexRel.OneReader.GroupSccNextRank

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

/-- No recursive result premise is needed at any nongroup atom position.
The local budget witnesses execute the entire compiled atom with its actual
canonical owner, retaining full ASTs or exact raw diagnostics. -/
theorem sccAtomNonGroupLocal {img : Array String}
    (gate : ParserAtomLeaves.groupCheck img = true) (p : Policy) (input : String)
    (a b c : Val) (rest : List Val) (invoke : Invoke) (pos fuel : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    (bounded : pos ≤ input.toList.length) (enough : sccFuel input pos ≤ fuel)
    (nonGroup : ∀ e, peek input pos = some e → e.character ≠ '(') :
    let cfg := ParserAtomLeaves.leafCfg p.alphabet a b c p.dotMatchesNewline rest
    ∃ clip classFuel blocks, SccModelCall input cfg ((ParserSites.layer p input fuel).leaf pos)
      (sccAtom img {sccTestBudget with atomClip:=clip,atomClass:=classFuel,atomBlocks:=blocks}
        invoke (Owner input pos cfg)) := by
  have positive : 0 < fuel := by unfold sccFuel at enough; omega
  cases fuel with
  | zero => omega
  | succ n =>
    let cfg := ParserAtomLeaves.leafCfg p.alphabet a b c p.dotMatchesNewline rest
    dsimp only
    obtain ⟨out,stop,clip,classFuel,blocks,stopBound,model,ran⟩ :=
      ParserAtomLeaves.runAtomNonGroupModelBounded gate p input pos a b c rest
        (sccRebaseAlt invoke input cfg) (ParserSites.layer p input n).alt len scalarFits bounded bytes nonGroup
    let budget := {sccTestBudget with atomClip:=clip,atomClass:=classFuel,atomBlocks:=blocks}
    have actual := sccAtom_exact budget invoke input cfg pos stop out (by simpa [budget,cfg] using ran 0)
    refine ⟨clip,classFuel,blocks,?_⟩
    change SccModelCall input cfg (ParserSites.atomStep p input (ParserSites.layer p input n).alt pos)
      (sccAtom img budget invoke (Owner input pos cfg))
    cases site : ParserSites.atomStep p input (ParserSites.layer p input n).alt pos with
    | error f =>
      have eq : out = .node "Err" [Brace.rawError f.report] := by
        simpa [site,ParserAtomLeaves.atomModelResult,ClassParser.err] using model
      exact ⟨stop,stopBound,by simpa [eq] using actual⟩
    | ok x =>
      obtain ⟨same,next⟩ : out = .node "Ok" [modelValue x.expr] ∧ stop = x.next := by
        simpa [site,ParserAtomLeaves.atomModelResult,ClassParser.ok] using model
      simpa [SccModelCall,same,next] using actual

end RegexRel.OneReader.ParserGroup
