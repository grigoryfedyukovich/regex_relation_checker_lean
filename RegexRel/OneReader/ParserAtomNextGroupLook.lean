import RegexRel.OneReader.ParserAtomNextGroupWorld

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem groupPrefixError {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e look : Entry)
    (held : LeafState s input pos cfg e) (logged : s dropSlot = dropLogStart)
    (read : peek input pos = some look) (len : (charIndices input).length < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (isPrefix : look.character.toNat = 63) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 23 s
      (leafPost (err (FrontendErrors.error (.node "Unsupported" []) groupPrefixMessage e.offset
        (look.offset+1) (FrontendErrors.present groupPrefixHint))) (ownerValue input pos)) := by
  obtain ⟨self,own,config,start,ch,stop⟩ := held
  change s 180 = _ at own
  have pe : invokePeek img (ownerValue input pos) = some (opt (some (Cursor.entry look))) := by
    simpa [ownerValue,Cursor.result,read,opt] using peek_exact g.base.cursor input pos configRef len fits
  have width : look.character.utf8Size = 1 := by
    have h : look.character = '?' := Char.toNat_inj.mp (by simpa using isPrefix)
    rw [h]; rfl
  have spanFits : look.offset + 1 < 2^64 := by
    rw [←width,←(bump_success input pos look read).2.2.2.1]
    exact lt_of_le_of_lt (offset_bounded input (pos+1)) bytes
  group_step 23 [self,own,pe]
  group_step 24 [Cursor.entry]
  group_step 25 [add_exact _ _ spanFits]
  group_step 26 [start,span_exact g.base.span]
  have un := FrontendErrors.unsupported_exact g.base.newErr g.unsupported groupPrefixMessage e.offset (look.offset+1)
  change FrontendErrors.unsupported img groupPrefixMessage (span e.offset (look.offset+1)) = _ at un
  simp only [groupPrefixMessage] at un
  group_step 27 [un]
  have hh := FrontendErrors.hint_exact g.hint (.node "Unsupported" []) groupPrefixMessage e.offset
    (look.offset+1) FrontendErrors.absent groupPrefixHint
  simp only [groupPrefixMessage,groupPrefixHint] at hh
  group_step 28 [hh]
  group_step 29 []
  refine Returns.done leafAt71 rfl rfl ?_
  simp [leafPost,Store.set,ownerSlot,err,own,groupPrefixMessage,groupPrefixHint]

end RegexRel.OneReader.ParserAtomLeaves
