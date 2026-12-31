import RegexRel.OneReader.GroupSccNextAltOwner
import RegexRel.OneReader.GroupSccNextSpineDispatcher

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence stopsConcat concatNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Phase-ranked depth, distinct from the independent model's fuel.
Within a character position calls descend alt→concat→repeat→atom.
The atom→alt recursive edge consumes an opening delimiter first. -/
def sccRank (input : String) (id : Id) (pos : Nat) : Nat :=
  match id with
  | .atom => 4*(input.toList.length-pos)+2
  | .repeat => 4*(input.toList.length-pos)+3
  | .concat => 4*(input.toList.length-pos)+4
  | .alt => 4*(input.toList.length-pos)+5
  | .peek | .bump | .offset => 1

theorem sccRank_atomAlt (input : String) (pos : Nat) (room : pos+1 ≤ input.toList.length) :
    sccRank input .alt (pos+1) < sccRank input .atom pos := by
  simp [sccRank]; omega

theorem sccRank_repeatAtom (input : String) (pos : Nat) :
    sccRank input .atom pos < sccRank input .repeat pos := by simp [sccRank]

theorem sccRank_concatRepeat (input : String) (base pos : Nat) (later : base ≤ pos) :
    sccRank input .repeat pos < sccRank input .concat base := by simp [sccRank]; omega

theorem sccRank_altConcat (input : String) (base pos : Nat) (later : base ≤ pos) :
    sccRank input .concat pos < sccRank input .alt base := by simp [sccRank]; omega

/-- Normalize all four independent source-model phases to a common AST
and next-position result. No actual answer is computed by this function. -/
def sccSite (policy : Policy) (input : String) (fuel : Nat) (id : Id) (pos : Nat) : ParserSites.Result Parsed :=
  match id with
  | .atom => (ParserSites.layer policy input fuel).leaf pos
  | .repeat => (layerRepeat policy input fuel pos).map fun (body,next) => ⟨body,next⟩
  | .concat => ((ParserSites.layer policy input fuel).cat pos).map fun seq =>
      ⟨concatNode input pos seq.next seq.expressions,seq.next⟩
  | .alt => (ParserSites.layer policy input fuel).alt pos
  | .peek | .bump | .offset => .ok ⟨.empty (sourceSpan input pos pos),pos⟩

def SccModelCall (input : String) (config : Val) (model : ParserSites.Result Parsed)
    (actual : Option (Val × Val)) : Prop :=
  match model with
  | .ok x => actual = some (.node "Ok" [modelValue x.expr],Owner input x.next config)
  | .error f => ∃ stop, stop ≤ input.toList.length ∧
      actual = some (.node "Err" [Brace.rawError f.report],Owner input stop config)

def SccSiteRefines (policy : Policy) (input : String) (config : Val) (fuel : Nat) (id : Id) (pos : Nat)
    (actual : Option (Val × Val)) : Prop :=
  match id with
  | .atom | .repeat | .concat | .alt =>
      SccModelCall input config (sccSite policy input fuel id pos) actual
  | .peek | .bump | .offset => True

def sccFuel (input : String) (pos : Nat) : Nat := 6*(input.toList.length-pos)+6

theorem sccSite_stable (policy : Policy) (input : String) (fuel other : Nat) (id : Id) (pos : Nat)
    (inside : pos ≤ input.toList.length)
    (here : 6*(input.toList.length-pos)+3 ≤ fuel) (there : 6*(input.toList.length-pos)+3 ≤ other) :
    sccSite policy input fuel id pos = sccSite policy input other id pos := by
  cases id with
  | atom => simp [sccSite,(siteLayer_stable policy input fuel).1 pos other inside (by omega) (by omega)]
  | «repeat» => simp [sccSite,siteRepeat_stable policy input fuel pos other inside (by omega) (by omega)]
  | concat => simp [sccSite,(siteLayer_stable policy input fuel).2.1 pos other inside (by omega) (by omega)]
  | alt => simp [sccSite,(siteLayer_stable policy input fuel).2.2.2 pos other inside here there]
  | peek | bump | offset => rfl

theorem sccRefines_stable (policy : Policy) (input : String) (config : Val) (fuel other : Nat)
    (id : Id) (pos : Nat) (actual : Option (Val × Val)) (inside : pos ≤ input.toList.length)
    (here : 6*(input.toList.length-pos)+3 ≤ fuel) (there : 6*(input.toList.length-pos)+3 ≤ other) :
    SccSiteRefines policy input config fuel id pos actual ↔
      SccSiteRefines policy input config other id pos actual := by
  have stable := sccSite_stable policy input fuel other id pos inside here there
  cases id <;> simp only [SccSiteRefines,stable]

/-- At one depth all ranked positions and rows share the same actual
executable callback, not one model-valued fixture per invocation. -/
def SccRanked (policy : Policy) (input : String) (config : Val) (depth : Nat) (invoke : Invoke) : Prop :=
  ∀ id pos, pos ≤ input.toList.length → sccRank input id pos ≤ depth →
    ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines policy input config fuel id pos (invoke id (Owner input pos config))

theorem sccRanked_atom (policy : Policy) (input : String) (config : Val) (invoke : Invoke)
    (depth fuel pos : Nat) (known : SccRanked policy input config depth invoke)
    (inside : pos ≤ input.toList.length) (rank : sccRank input .repeat pos ≤ depth+1)
    (enough : 6*(input.toList.length-pos)+3 ≤ fuel) :
    (match (ParserSites.layer policy input fuel).leaf pos with
      | .ok x => invoke .atom (Owner input pos config) =
          some (.node "Ok" [modelValue x.expr],Owner input x.next config)
      | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .atom (Owner input pos config) =
          some (.node "Err" [Brace.rawError f.report],Owner input stop config)) := by
  have smaller := sccRank_repeatAtom input pos
  exact known .atom pos inside (by omega) fuel enough

theorem sccRanked_repeat (policy : Policy) (input : String) (config : Val) (invoke : Invoke)
    (depth base : Nat) (known : SccRanked policy input config depth invoke)
    (rank : sccRank input .concat base ≤ depth+1) :
    RepeatLayerBoundedFrom invoke policy input config base := by
  intro fuel pos later inside enough stopped
  have smaller := sccRank_concatRepeat input base pos later
  have actual := known .repeat pos inside (by omega) fuel enough
  cases h : layerRepeat policy input fuel pos with
  | error f => simpa [SccSiteRefines,sccSite,SccModelCall,h,Except.map] using actual
  | ok pair =>
    rcases pair with ⟨body,next⟩
    simpa [SccSiteRefines,sccSite,SccModelCall,h,Except.map] using actual

theorem sccRanked_concat (policy : Policy) (input : String) (config : Val) (invoke : Invoke)
    (depth base : Nat) (known : SccRanked policy input config depth invoke)
    (rank : sccRank input .alt base ≤ depth+1) :
    ConcatLayerBoundedFrom invoke policy input config base := by
  intro fuel pos later inside enough
  have smaller := sccRank_altConcat input base pos later
  have actual := known .concat pos inside (by omega) fuel (by omega)
  cases h : (ParserSites.layer policy input fuel).cat pos with
  | error f => simpa [SccSiteRefines,sccSite,SccModelCall,h,Except.map] using actual
  | ok seq => simpa [SccSiteRefines,sccSite,SccModelCall,h,Except.map] using actual

/-- Local atom proof obligation remaining for full SCC induction. It
requires only the direct alt callback one character later, no final
atom/repeat/concat result from the model. The callback is itself resolved
by the phase rank, and canonical error owners are essential. -/
def SccAtomWithAlt (img : Array String) (policy : Policy) (input : String) (config : Val) : Prop :=
  ∀ invoke pos fuel, pos ≤ input.toList.length → sccFuel input pos ≤ fuel →
    (∀ innerFuel, pos+1 ≤ input.toList.length → 6*(input.toList.length-(pos+1))+3 ≤ innerFuel →
      SccModelCall input config ((ParserSites.layer policy input innerFuel).alt (pos+1))
        (invoke .alt (Owner input (pos+1) config))) →
    ∃ clip classFuel blocks, SccModelCall input config ((ParserSites.layer policy input fuel).leaf pos)
      (sccAtom img {sccTestBudget with atomClip:=clip,atomClass:=classFuel,atomBlocks:=blocks}
        invoke (Owner input pos config))

theorem sccRanked_altChild (policy : Policy) (input : String) (config : Val) (invoke : Invoke)
    (depth pos : Nat) (known : SccRanked policy input config depth invoke)
    (rank : sccRank input .atom pos ≤ depth+1) :
    ∀ innerFuel, pos+1 ≤ input.toList.length → 6*(input.toList.length-(pos+1))+3 ≤ innerFuel →
      SccModelCall input config ((ParserSites.layer policy input innerFuel).alt (pos+1))
        (invoke .alt (Owner input (pos+1) config)) := by
  intro fuel inside enough
  have smaller := sccRank_atomAlt input pos inside
  exact known .alt (pos+1) inside (by omega) fuel enough

end RegexRel.OneReader.ParserGroup
