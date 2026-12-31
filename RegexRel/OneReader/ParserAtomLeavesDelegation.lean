import RegexRel.OneReader.ParserAtomLeavesCore

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

macro "finish_leaf" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine Returns.done leafAt71 rfl rfl ?_; simp [leafPost,ownerSlot,$h,*] <;> rfl))

theorem escapeTail {img : Array String} (clipFuel classFuel : Nat) (s : Store)
    (input : String) (pos : Nat) (cfg : Val) (e : Entry) (out next : Val)
    (held : LeafState s input pos cfg e)
    (ran : EscapeLiteral.invokeEscape img (ownerValue input pos) cfg false = some (out,next)) :
    Returns (leafWorld img clipFuel classFuel) code56131 14 s (leafPost out next) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 1 = .ref 180 [] at self
  leaf_step 14 [escapeCall,self,owner,config,ran]
  finish_leaf []

theorem classTail {img : Array String} (clipFuel classFuel : Nat) (s : Store)
    (input : String) (pos : Nat) (cfg : Val) (e : Entry) (out next : Val)
    (held : LeafState s input pos cfg e)
    (ran : invokeClass img clipFuel classFuel (ownerValue input pos) cfg e.offset = some (out,next)) :
    Returns (leafWorld img clipFuel classFuel) code56131 16 s (leafPost out next) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 1 = .ref 180 [] at self
  leaf_step 16 [classCall,self,owner,config,start,ran]
  finish_leaf []

end RegexRel.OneReader.ParserAtomLeaves
