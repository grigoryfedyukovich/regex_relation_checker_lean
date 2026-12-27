module

public import RegexRel.SourceMatch.Trust.MirClassWalk14

/-! Class entry composition: the actual opening bracket, caret prefix,
and finite walk share the mutable parser object. For malformed
patterns the same diagnostic is returned; on successful scans the
same receiver has advanced to the returned class stopping position. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassEntry14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open MirClassCursor14 (inspected take)
open MirClassItem14 (finalCell)
open RustParserClass (ClassWalk)
open RegexSourceLanguage (Policy)
open ParserSites (Result)

structure EntryResult where
  cell : Cell (Cursor Policy)
  invert : Bool
  walked : ClassWalk

def afterOpen {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor Policy)) (r : Ref)
    (start : Nat) : Option (Result EntryResult) := do
  let s ← read c r
  let pref ← MirClassHead14.negate i route c r
  let result ← MirClassWalk14.walk i route esc r start (s.input.toList.length+1) false pref.cell
  return result.map (fun out => ⟨out.cell,pref.chosen,out.walked⟩)

theorem after_open_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor Policy)) (r : Ref)
    (s : Cursor Policy) (start : Nat)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1) :
    ∃ n, afterOpen i route esc c r start =
      some ((ClassLoop.entries ClassLoop.control s.config s.input start).map
        (fun (invert,walked) => ⟨finalCell c s n walked.stop,invert,walked⟩)) := by
  unfold afterOpen ClassLoop.entries
  rw [live,MirClassHead14.negate_exact i route c r s start live exclusive related width position]
  simp only [Bind.bind,Option.bind_some]
  by_cases negated : ClassLoop.negated ClassLoop.control s.input start = true
  · rw [negated]
    let next := finalCell c s 2 (start+2)
    let sn := {s with pos := start+2}
    have liveNext : read next r = some sn := MirClassItem14.read_final c r s 2 (start+2) live
    obtain ⟨n,ran⟩ := MirClassWalk14.walk_exact i route esc r start (s.input.toList.length+1) false
      next sn liveNext exclusive related width
    change ∃ k, ((MirClassWalk14.walk i route esc r start (s.input.toList.length+1) false next).bind
      (fun out => some (out.map (fun result => (⟨result.cell,true,result.walked⟩ : EntryResult))))) = _
    rw [ran]
    refine ⟨2+n,?_⟩
    cases result : ClassLoop.walk ClassLoop.control s.config s.input start (s.input.toList.length+1) false (start+2) with
    | error err => simp [sn,result,Except.map,Except.bind,Bind.bind,Pure.pure,Except.pure]
    | ok w => simp [sn,result,finalCell,next,Nat.add_assoc,Except.map,Except.bind,Bind.bind,Pure.pure,Except.pure]
  · have notNeg := Bool.eq_false_iff.mpr negated
    rw [notNeg]
    have liveNext : read (inspected c) r = some s := (MirClassCursor14.read_inspected c r).trans live
    obtain ⟨n,ran⟩ := MirClassWalk14.walk_exact i route esc r start (s.input.toList.length+1) false
      (inspected c) s liveNext exclusive related width
    change ∃ k, ((MirClassWalk14.walk i route esc r start (s.input.toList.length+1) false (inspected c)).bind
      (fun out => some (out.map (fun result => (⟨result.cell,false,result.walked⟩ : EntryResult))))) = _
    rw [ran]
    refine ⟨1+n,?_⟩
    rw [position]
    cases result : ClassLoop.walk ClassLoop.control s.config s.input start (s.input.toList.length+1) false (start+1) with
    | error err => simp [result,Except.map,Except.bind,Bind.bind,Pure.pure,Except.pure]
    | ok w => simp [result,finalCell,inspected,Nat.add_assoc,Except.map,Except.bind,Bind.bind,Pure.pure,Except.pure]

def fromAtom {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor Policy)) (r : Ref) :
    Option (Result EntryResult) := do
  let s ← read c r
  let opening ← take c r
  guard (opening.item.character = '[')
  afterOpen i route esc opening.cell r s.pos

theorem from_atom_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor Policy)) (r : Ref) (s : Cursor Policy)
    (e : RustParserStream.Entry)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) (seen : RustParserStream.peek s.input s.pos = some e)
    (isBracket : e.character = '[') :
    ∃ n, fromAtom i route esc c r =
      some ((ClassLoop.entries ClassLoop.control s.config s.input s.pos).map
        (fun (invert,walked) => ⟨finalCell c s n walked.stop,invert,walked⟩)) := by
  unfold fromAtom
  rw [live,MirClassCursor14.take_exact c r s live exclusive related width,seen]
  have position : (advance s).pos = s.pos+1 := by simp [advance,RustParserStream.bump,seen]
  obtain ⟨n,ran⟩ := after_open_exact i route esc (updated c s) r (advance s) s.pos
    (MirCursorModel14.read_updated c r s live) exclusive related width position
  simp only [Option.map_some,Bind.bind,Option.bind_some,isBracket,guard]
  rw [ran]
  refine ⟨1+n,?_⟩
  cases result : ClassLoop.entries ClassLoop.control s.config s.input s.pos with
  | error err => simp [advance,Except.map,result]
  | ok pair =>
    obtain ⟨invert,w⟩ := pair
    simp [finalCell,updated,advance,Except.map,result,Nat.add_assoc]

end RegexRel.SourceMatch.Trust.MirClassEntry14
