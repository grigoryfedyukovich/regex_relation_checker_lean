import RegexRel.OneReader.ParserAtomNextGroupCloseEOF
import RegexRel.OneReader.ParserAtomNextGroupCloseOk

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

section
variable (wrongClose : ∀ {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos lo hi : Nat) (kind : Val) (e : Entry)
    (own : s ownerSlot = ownerValue input pos) (child : s 28 = expr kind lo hi)
    (logged : s dropSlot = dropLogStart)
    (bumped : s 39 = opt (some (Cursor.entry e))) (wrong : e.character ≠ ')')
    (spanFits : e.offset+e.character.utf8Size < 2^64) ,
    Returns (groupWorld img clipFuel classFuel alt) code56131 38 s
      (fun t => leafPost (err (FrontendErrors.error (.node "Syntax" []) (closeMessage e.character) e.offset
        (e.offset+e.character.utf8Size) FrontendErrors.absent)) (ownerValue input pos) t ∧ groupDropPost (expr kind lo hi) t))
include wrongClose
theorem groupAltSuccessWithWrongClose {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos next lo hi : Nat) (cfg : Val) (e : Entry) (kind : Val)
    (held : LeafState s input pos cfg e) (logged : s dropSlot = dropLogStart)
    (called : alt (ownerValue input pos) = some (ok (expr kind lo hi),ownerValue input next))
    (len : (charIndices input).length < 2^64) (fit : next < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 30 s
      (leafPost (closeSpec input next e.offset kind).1 (ownerValue input (closeSpec input next e.offset kind).2)) := by
  obtain ⟨self,own,config,start,ch,stop⟩ := held
  change s 180 = _ at own
  change s 1 = .ref 180 [] at self
  change s 190 = _ at logged
  group_step 30 [self,own,called]
  group_step 31 []
  group_step 32 []
  have bp := bumpAt g.base.cursor input next len fit
  cases read : peek input next with
  | none =>
    have bumped : invokeBump img (ownerValue input next) = some (opt none,ownerValue input next) := by
      simpa [bump,read,Cursor.result,opt] using bp
    group_step 33 [self,Store.set,bumped]
    simp only [closeSpec,read]
    refine returnsWeaken (closeEofTail g clipFuel classFuel alt _ input next e.offset lo hi kind ?_ ?_ ?_ ?_ ?_ ?_) (fun _ h => h.1)
    all_goals simp [opt,Store.set,ownerSlot,dropSlot,parserRef,self,own,start,logged]
  | some closer =>
    have bumped : invokeBump img (ownerValue input next) = some (opt (some (Cursor.entry closer)),ownerValue input (next+1)) := by
      simpa [bump,read,Cursor.result,opt] using bp
    group_step 33 [self,Store.set,bumped]
    have spanFits : closer.offset+closer.character.utf8Size < 2^64 := by
      rw [←(bump_success input next closer read).2.2.2.1]
      exact lt_of_le_of_lt (offset_bounded input (next+1)) bytes
    by_cases correct : closer.character = ')'
    · have width : closer.character.utf8Size = 1 := by rw [correct]; rfl
      rw [width] at spanFits
      simp [closeSpec,read,correct]
      refine closeOkTail g clipFuel classFuel alt _ input (next+1) e.offset lo hi closer.offset kind ?_ ?_ ?_ ?_ spanFits
      all_goals simp [opt,Store.set,ownerSlot,dropSlot,parserRef,self,own,start,logged,Cursor.entry,correct]
    · simp [closeSpec,read,correct]
      refine returnsWeaken (wrongClose g clipFuel classFuel alt _ input (next+1) lo hi kind closer ?_ ?_ ?_ ?_ correct spanFits) (fun _ h => h.1)
      all_goals simp [opt,Store.set,ownerSlot,dropSlot,parserRef,self,own,start,logged]


end
end RegexRel.OneReader.ParserAtomLeaves
