module

public import RegexRel.SourceMatch.Trust.NativeClassPinned14
public import RegexRel.SourceMatch.Trust.MirAtomDispatch14

/-! Feed the class arm from the actual typed atom bump. The logical
position indexes scalars. Local 2 of parse_atom carries the byte offset.
Both come from the receiver used for dispatch. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAtomClass14

open NativeClassReplay14 (Caller Ready)
open NativeClassEnd14 (ReturnedClass view)
open NativeClassReserve14 (quick)
open NativeClassOutcome14 (Reached)
open NativeClassSurvivors14 (Restored)
open NativeClassScan14 (InputCell)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter Exec)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset sourceSpan)

def edges : List (Nat × String) :=
  [(56361,"    bb16: {"),
   (56362,"        _0 = Parser::<'_>::parse_class(copy _1, copy _2) -> [return: bb71, unwind unreachable];"),
   (56623,"    bb71: {"),
   (56624,"        return;")]

def admitted (rows : List String) : Bool :=
  edges.all fun e => rows[e.1-1]? == some e.2

structure Image (raw : ByteArray) (manifest : String) where
  cls : NativeClassPinned14.Image raw manifest
  atom : AtomDispatch13.Image (Artifact.rows cls.parser.native.member.cleanup.update.calls.raw.capture.image)
  bound : admitted (NativeClassPinned14.lines cls.parser) = true

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) := do
  let cls ← NativeClassPinned14.load raw manifest
  let atom ← AtomDispatch13.load (Artifact.rows cls.parser.native.member.cleanup.update.calls.raw.capture.image)
  if ok : admitted (NativeClassPinned14.lines cls.parser) = true then return ⟨cls,atom,ok⟩ else none

theorem captures (im : Image raw manifest) :
    ∀ e, ∀ (_mem : e ∈ edges ++ NativeClassPinned14.rows),
      (NativeClassPinned14.lines im.cls.parser)[e.1-1]? = some e.2 := by
  intro e mem
  rcases List.mem_append.mp mem with h | h
  · exact eq_of_beq (List.all_eq_true.mp im.bound e h)
  · exact NativeClassPinned14.bound im.cls e h

structure Call where
  cell : InputCell
  start : Nat
  byte : Nat

variable (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (owner : Nat)
  (cell : InputCell) (c : Caller) (s : Cursor Policy)

def dispatch : Option Call := do
  let next ← MirAtomDispatch14.route im.atom cell r
  let site ← next.reached
  guard (site.dest = 16)
  return ⟨next.cell,site.next-1,site.item.offset⟩

def run : Exec ReturnedClass :=
  MirPaid14.bind (MirPaid14.lift (dispatch im r cell)) fun cut =>
    NativeClassPinned14.run im.cls m a r cut.start owner cut.cell c

theorem routed (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[') :
    dispatch im r cell = some ⟨updated cell s,s.pos,currentOffset s.input s.pos⟩ ∧
    read (updated cell s) r = some {s with pos := s.pos+1} ∧
    e.offset = currentOffset s.input s.pos ∧
    e.offset + 1 = currentOffset s.input (s.pos+1) ∧
    e.offset + 1 < 2^64 := by
  obtain ⟨bump,_,offset,stop,_⟩ := RustParserStream.bump_success _ _ _ atOpen
  rw [bracket,show '['.utf8Size = 1 by decide] at stop
  refine ⟨?_,?_,offset,stop.symm,stop ▸ (RustParserStream.offset_bounded _ _).trans_lt width⟩
  · unfold dispatch
    rw [MirAtomDispatch14.route_exact im.atom cell r s live exclusive related width,atOpen]
    simp [bracket,AtomDispatch13.destination,offset]
  · simpa [advance,bump] using MirCursorModel14.read_updated cell r s live

theorem skipped (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (other : ∀ e, peek s.input s.pos = some e → e.character ≠ '[') :
    dispatch im r cell = none := by
  unfold dispatch
  rw [MirAtomDispatch14.route_exact im.atom cell r s live exclusive related width]
  cases h : peek s.input s.pos with
  | none => rfl
  | some e =>
    have ne : AtomDispatch13.destination e.character ≠ 16 := by
      have := other e h
      unfold AtomDispatch13.destination
      split_ifs <;> simp_all
    simp [ne]

theorem execute (ready : Ready c) (slots : NativeClassTail14.vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63) :
    MirPaid14.bind (run im m a r owner cell c) view =
      NativeClassParser14.reference im.cls.parser m a r s.pos owner (updated cell s) s.config.alphabet ∧
    ∀ result, (run im m a r owner cell c).output = .ok (some result) →
      Reached im.cls.parser m a r s.pos owner c s.input s.config.alphabet result ∧ Restored c result := by
  obtain ⟨route,next,_⟩ := routed im r cell s live exclusive related width atOpen bracket
  rw [run,route,MirPaid14.lift_some]
  exact (NativeClassPinned14.checked_execution im.cls m a r s.pos owner (updated cell s) c
    {s with pos := s.pos+1} ready slots next exclusive related width rfl space).2

end RegexRel.SourceMatch.Trust.NativeAtomClass14
