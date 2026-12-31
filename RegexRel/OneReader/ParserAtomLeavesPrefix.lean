import RegexRel.OneReader.ParserAtomLeavesCore

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem leafPrefix {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (fits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64) (P : Store → Prop)
    (tail : ∀ t, LeafPending t input (pos+1) cfg e →
      Returns (leafWorld img clipFuel classFuel) code56131 8 t P) :
    Returns (leafWorld img clipFuel classFuel) code56131 0 (leafFrame (ownerValue input pos) cfg) P := by
  have bp : invokeBump img (ownerValue input pos) = some (opt (some (Cursor.entry e)),ownerValue input (pos+1)) := by
    simpa [bump,read,Cursor.result,opt] using bumpAt g.cursor input pos len fits
  leaf_step 0 [leafFrame,bp]
  leaf_step 1 [leafFrame,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  leaf_step 2 []
  leaf_step 3 []
  leaf_step 5 [Cursor.entry]
  leaf_step 7 [add_exact _ _ spanFits]
  apply tail
  constructor <;> simp [leafFrame,ownerSlot,configSlot,parserRef,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]

end RegexRel.OneReader.ParserAtomLeaves
