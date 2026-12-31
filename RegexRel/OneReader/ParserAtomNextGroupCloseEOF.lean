import RegexRel.OneReader.ParserAtomNextGroupCloseDefs

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem closeEofTail {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos start lo hi : Nat) (kind : Val)
    (self : s 1 = parserRef) (own : s ownerSlot = ownerValue input pos)
    (opening : s 2 = .nat start) (child : s 28 = expr kind lo hi)
    (logged : s dropSlot = dropLogStart) (bumped : s 39 = opt none) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 38 s
      (fun t => leafPost (err (FrontendErrors.error (.node "Syntax" []) "unterminated group" start input.utf8ByteSize FrontendErrors.absent))
        (ownerValue input pos) t ∧ groupDropPost (expr kind lo hi) t) := by
  change s 180 = _ at own
  change s 190 = _ at logged
  group_step 38 [bumped]
  group_step 40 [self,own,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  group_step 35 [opening,span_exact g.base.span]
  group_step 36 [syntaxLeaf_exact g.base]
  group_step 37 []
  group_step 70 [child,logged,dropLogStart,expr]
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,groupDropPost,Store.set,ownerSlot,dropSlot,err,own,child,logged,dropLogStart,expr]

theorem groupAltError {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos next : Nat) (cfg : Val) (e : Entry) (diagnostic : Val)
    (held : LeafState s input pos cfg e)
    (called : alt (ownerValue input pos) = some (err diagnostic,ownerValue input next)) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 30 s
      (leafPost (err diagnostic) (ownerValue input next)) := by
  obtain ⟨self,own,config,start,ch,stop⟩ := held
  change s 180 = _ at own
  group_step 30 [self,own,called]
  group_step 31 []
  group_step 32 []
  group_step 34 []
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,Store.set,ownerSlot,err]


end RegexRel.OneReader.ParserAtomLeaves
