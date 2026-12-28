module

public import RegexRel.SourceMatch.Trust.NativeParserStore14
public import RegexRel.SourceMatch.Trust.NativeParserFramePinned14

/-! Bind the frame tables, atom arms, and repetition successor to one
certificate. The caller supplies neither a second image nor a decoded
argument vector. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserSite14

open NativeParserStore14 (Physical)
open NativeParserFrame14 (atomFrame classFrame classRoom VacantAbove)
open NativeParserStack14 (atomIn classIn)
open NativeParserTransfer14 (entry descend)
open MirBorrow14 (Ref)

def lines (im : NativeAtomDot14.Image raw manifest) :=
  NativeClassPinned14.lines im.parser.cls.parser

structure Image (raw : ByteArray) (manifest : String) where
  atom : NativeAtomDot14.Image raw manifest
  frames : NativeParserFramePinned14.checked (lines atom) = true
  repeatSite : NativeRepeatReturn14.Image (lines atom)

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) := do
  let im ← NativeAtomDot14.load raw manifest
  if ok : NativeParserFramePinned14.checked (lines im) = true then
    let ret ← NativeRepeatReturn14.load (lines im)
    return ⟨im,ok,ret⟩
  else none

def layout (im : Image raw manifest) : NativeParserFramePinned14.Image raw manifest :=
  ⟨im.atom.parser.cls.parser.native.member.cleanup.update.calls.raw.capture,im.frames⟩

theorem captures (im : Image raw manifest) :
    ∀ e, ∀ (_mem : e ∈ NativeParserFramePinned14.edges ++ NativeRepeatReturn14.rows ++
      NativeAtomDot14.rows ++ NativeAtomClass14.edges), (lines im.atom)[e.1-1]? = some e.2 := by
  intro e mem
  simp only [List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact (layout im).edge h
  · exact im.repeatSite.captures e h
  · exact NativeAtomDot14.captures im.atom _ h
  · exact NativeAtomClass14.captures im.atom.parser _ (List.mem_append_left _ h)

def receiver (b : Nat) (t : Physical) : Option Ref := do
  let .initialized (.self r) := t ((atomFrame b).base+1) | none
  return r

def arguments (b : Nat) (t : Physical) : Option (Ref × Nat) := do
  let .initialized (.self r) := t ((classFrame b).base+1) | none
  let .initialized (.word lo) := t ((classFrame b).base+2) | none
  return (r,lo)

theorem receiver_eq (b : Nat) (s : Physical) (r : Ref) :
    receiver b (atomIn b s r) = some r := by
  simp [receiver,NativeParserStack14.atom_self]

theorem arguments_eq (b : Nat) (s : Physical) (r : Ref) (lo : Nat) :
    arguments b (classIn b s r lo) = some (r,lo) := by
  obtain ⟨self,byte⟩ := NativeParserStack14.class_args b s r lo
  simp [arguments,self,byte]

end RegexRel.SourceMatch.Trust.NativeParserSite14
