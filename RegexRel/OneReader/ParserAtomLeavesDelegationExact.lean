import RegexRel.OneReader.ParserAtomLeavesDelegation

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- The escape-call branch of the real atom body, with the callee established
by the pinned whole-body theorem rather than an assumed first-party result. -/
theorem escapeTailExact {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (mode : Alphabet) (fields : List Val) (e : Entry)
    (held : LeafState s input pos (cfgValue mode fields) e)
    (prior : peek input (pos-1) = some e)
    (len : (charIndices input).length < 2^64) (fit : pos < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    Returns (leafWorld img clipFuel classFuel) code56131 14 s
      (leafPost (EscapeLiteral.escapeSpec mode false input pos) (ownerValue input (bump input pos).2)) := by
  exact escapeTail clipFuel classFuel s input pos (cfgValue mode fields) e _ _ held
    (EscapeLiteral.invokeEscape_exact g.escape mode input pos configRef fields false e prior len fit bytes)

/-- The class-call branch of the real atom body, with its complete success or
diagnostic result and final cursor computed by the checked class function. -/
theorem classTailExact {img : Array String} (g : LeafReady img)
    (s : Store) (input : String) (pos : Nat) (mode : Alphabet) (fields : List Val) (e : Entry)
    (held : LeafState s input pos (cfgValue mode fields) e)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (bounded : pos ≤ input.toList.length) :
    ∃ out stop clipFuel classFuel, classSpec mode input pos e.offset = some (out,stop) ∧
      Returns (leafWorld img clipFuel classFuel) code56131 16 s (leafPost out (ownerValue input stop)) := by
  obtain ⟨out,stop,clip,fuel,spec,ran⟩ := invokeClass_body_exact g.cls mode fields input e.offset pos configRef
    len scalarFits bytes bounded
  exact ⟨out,stop,clip,fuel,spec,classTail clip fuel s input pos (cfgValue mode fields) e _ _ held (by simpa [ownerValue] using ran 0)⟩

end RegexRel.OneReader.ParserAtomLeaves
