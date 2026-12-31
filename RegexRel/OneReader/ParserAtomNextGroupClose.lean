import RegexRel.OneReader.ParserAtomNextGroupCloseConditional
import RegexRel.OneReader.ParserAtomNextGroupCloseMismatch

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem groupAltSuccess {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos next lo hi : Nat) (cfg : Val) (e : Entry) (kind : Val)
    (held : LeafState s input pos cfg e) (logged : s dropSlot = dropLogStart)
    (called : alt (ownerValue input pos) = some (ok (expr kind lo hi),ownerValue input next))
    (len : (charIndices input).length < 2^64) (fit : next < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 30 s
      (leafPost (closeSpec input next e.offset kind).1 (ownerValue input (closeSpec input next e.offset kind).2)) :=
  groupAltSuccessWithWrongClose closeMismatchTail g clipFuel classFuel alt s input pos next lo hi cfg e kind held logged called len fit bytes

end RegexRel.OneReader.ParserAtomLeaves
