import RegexRel.OneReader.ParserAtomLeavesCore

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem leafEof {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (input : String) (pos : Nat) (cfg : Val) (read : peek input pos = none)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    Returns (leafWorld img clipFuel classFuel) code56131 0 (leafFrame (ownerValue input pos) cfg)
      (leafPost (err (Decimal.syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize)) (ownerValue input pos)) := by
  have bp : invokeBump img (ownerValue input pos) = some (opt none,ownerValue input pos) := by
    simpa [bump,read,Cursor.result,opt] using bumpAt g.cursor input pos len fits
  have eof := EscapeLiteral.atomEof_exact g.eof g.errors input
  leaf_step 0 [leafFrame,bp]
  leaf_step 1 [leafFrame,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,eof]
  leaf_step 2 []
  leaf_step 3 []
  leaf_step 6 []
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,leafFrame,ownerSlot,err,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]

end RegexRel.OneReader.ParserAtomLeaves
