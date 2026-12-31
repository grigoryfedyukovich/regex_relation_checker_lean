import RegexRel.OneReader.ParserAtomNextGroupCloseDefs

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem closeMismatchTail {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos lo hi : Nat) (kind : Val) (e : Entry)
    (own : s ownerSlot = ownerValue input pos) (child : s 28 = expr kind lo hi)
    (logged : s dropSlot = dropLogStart)
    (bumped : s 39 = opt (some (Cursor.entry e))) (wrong : e.character ≠ ')')
    (spanFits : e.offset+e.character.utf8Size < 2^64) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 38 s
      (fun t => leafPost (err (FrontendErrors.error (.node "Syntax" []) (closeMessage e.character) e.offset
        (e.offset+e.character.utf8Size) FrontendErrors.absent)) (ownerValue input pos) t ∧ groupDropPost (expr kind lo hi) t) := by
  change s 180 = _ at own
  change s 190 = _ at logged
  have wrongNat : e.character.toNat ≠ 41 := by
    intro h
    exact wrong (Char.toNat_inj.mp (by simpa using h))
  have neqBit : (e.character.toNat == 41) = false := beq_eq_false_iff_ne.mpr wrongNat
  have test : (e.character.toNat != 41) = true := by simp [bne,neqBit]
  change s 39 = .node "Some" [.node "" [.nat e.offset,.char e.character]] at bumped
  group_step 38 [bumped]
  group_step 39 [Store.set,bumped,Cursor.entry,wrongNat,Ne.symm wrongNat,test]
  group_step 41 []
  group_step 42 [closeTemplate]
  group_step 43 []
  group_step 44 []
  group_step 45 []
  group_step 46 [add_exact _ _ spanFits]
  group_step 47 [span_exact g.base.span]
  group_step 48 [syntaxLeaf_exact g.base]
  group_step 49 []
  group_step 70 [child,logged,dropLogStart,expr]
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,groupDropPost,Store.set,ownerSlot,dropSlot,err,own,child,logged,dropLogStart,expr]


end RegexRel.OneReader.ParserAtomLeaves
