import RegexRel.OneReader.ParserAtomNextGroupWorld

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Group lookahead uses the actual pinned peek body, preserving the parser
owner, configuration and audited ordinary-drop log. The two continuations
are exactly the paths at the actual MIR blocks 23 and 30. -/
theorem groupLook {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (held : LeafState s input pos cfg e) (logged : s dropSlot = dropLogStart)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (P : Store → Prop)
    (onPrefix : ∀ t look, peek input pos = some look → look.character.toNat = 63 →
      LeafState t input pos cfg e → t dropSlot = dropLogStart →
      Returns (groupWorld img clipFuel classFuel alt) code56131 23 t P)
    (onOrdinary : ∀ t, ((peek input pos).map fun x => x.character.toNat) ≠ some 63 →
      LeafState t input pos cfg e → t dropSlot = dropLogStart →
      Returns (groupWorld img clipFuel classFuel alt) code56131 30 t P) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 17 s P := by
  obtain ⟨self,own,config,start,ch,stop⟩ := held
  change s 180 = _ at own
  change s 181 = _ at config
  change s 190 = _ at logged
  have pe := peek_exact g.base.cursor input pos configRef len fits
  change invokePeek img (ownerValue input pos) = _ at pe
  cases read : peek input pos with
  | none =>
    have call : invokePeek img (ownerValue input pos) = some (opt none) := by simpa [read,Cursor.result,opt] using pe
    group_step 17 [self,own,call]
    group_step 18 []
    group_step 19 []
    group_step 22 []
    apply onOrdinary
    · simp [read]
    · constructor <;> simp [Store.set,ownerSlot,configSlot,parserRef,self,own,config,start,ch,stop]
    · simp [Store.set,dropSlot,logged]
  | some look =>
    have call : invokePeek img (ownerValue input pos) = some (opt (some (Cursor.entry look))) := by
      simpa [read,Cursor.result,opt] using pe
    group_step 17 [self,own,call]
    group_step 18 []
    by_cases isPrefix : look.character.toNat = 63
    · group_step 20 [Cursor.entry,isPrefix]
      group_step 21 []
      group_step 22 []
      apply onPrefix _ look read isPrefix
      · constructor <;> simp [Store.set,ownerSlot,configSlot,parserRef,self,own,config,start,ch,stop]
      · simp [Store.set,dropSlot,logged]
    · group_step 20 [Cursor.entry,isPrefix,Ne.symm isPrefix]
      group_step 19 []
      group_step 22 []
      apply onOrdinary
      · simpa [read] using isPrefix
      · constructor <;> simp [Store.set,ownerSlot,configSlot,parserRef,self,own,config,start,ch,stop]
      · simp [Store.set,dropSlot,logged]

end RegexRel.OneReader.ParserAtomLeaves
