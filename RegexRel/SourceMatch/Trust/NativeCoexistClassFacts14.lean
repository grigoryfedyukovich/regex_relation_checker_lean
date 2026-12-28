module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassCursor14
public import RegexRel.SourceMatch.Trust.NativeVecPayStore14
public import RegexRel.SourceMatch.Trust.NativeRepeatClass14

/-! The successful captured class supplies the result owner and byte
extent. The owner is fresh for the caller's expression vector. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassFacts14

open NativeClassReplay14 (Caller Ready)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open MirBorrow14 (read)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def expression (s : Cursor Policy) (stop : Nat) (d : NativeClassDeliver14.Delivered) : Expr :=
  ⟨d.result,currentOffset s.input s.pos,currentOffset s.input stop⟩

theorem expression_eq (s : Cursor Policy) (stop : Nat) (d : NativeClassDeliver14.Delivered) :
    expression s stop d = NativeRepeatClass14.span s stop d := by rfl

structure Success (c : Caller) (s : Cursor Policy) (last : NativeClassScan14.InputCell) (stop : Nat) (d : NativeClassDeliver14.Delivered) : Prop where
  restored : NativeClassSurvivors14.Restored c (.ok last stop d)
  fresh : d.result ∉ c.kept
  address : d.result.address+24 ≤ d.limit
  width : d.limit < 2^64
  startByte : (expression s stop d).start < 2^64
  endByte : (expression s stop d).stop < 2^64
  progress : s.pos+1 ≤ stop
  bounded : stop ≤ s.entries.length
  arena : (NativeRepeatClass14.hold ⟨c.u,c.kept,c.limit⟩ d).Valid
  frame : d.out.stack c.f.base = .initialized (.ok d.result (currentOffset s.input s.pos) (currentOffset s.input stop))

theorem from_atom {raw manifest} {im : NativeAtomClass14.Image raw manifest}
    {m addr receiver owner cell} {c : Caller} {s : Cursor Policy} {last stop d}
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept) (slots : NativeClassTail14.vacant c)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    Success c s last stop d ∧ read last receiver = some {s with pos := stop} := by
  obtain ⟨reached,restored,census⟩ :=
    (NativeClassCensus14.atom ready exactly slots live exclusive related width atOpen bracket space).2 _ ran
  obtain ⟨_,_,_,_,_,_,_,closing,bound,_,post⟩ := reached
  have top := restored.fence
  obtain ⟨r,_,reg,_⟩ := restored.heap.live d.result (by simp [NativeClassSurvivors14.owners])
  have address := (top.bounds d.result (by simp [NativeClassSurvivors14.owners]) r reg).1
  obtain ⟨readEnd,enclosed⟩ := NativeClassNext14.returned m addr receiver owner cell c s im
    ready live exclusive related width atOpen bracket space ran
  have resultWidth := (enclosed.trans_lt space).trans (show 2^63 < 2^64 by decide)
  have progress := NativeQuantRunClassSpan14.returned_progress im m addr receiver owner cell c s
    ready live exclusive related width atOpen bracket space ran
  have inside := NativeCoexistClassCursor14.atom_stop ready live exclusive related width atOpen bracket space ran
  refine ⟨⟨restored,post.fresh,address,resultWidth,(RustParserStream.offset_bounded _ _).trans_lt width,bound,
    Nat.succ_le_of_lt progress,inside,census,?_⟩,readEnd⟩
  · simpa [closing] using post.placed

theorem fresh_expression {c s last stop d} (success : Success c s last stop d)
    {buffer : NativeVecPayStore14.State} {xs : List Expr}
    (same : buffer.arena.kept = c.kept) (owners : NativeVecPayStore14.Owners buffer xs) :
    (expression s stop d).place ∉ xs.map (·.place) := by
  intro already
  obtain ⟨x,listed,eq⟩ := List.mem_map.mp already
  have retained := owners.2 x listed
  rw [same,eq] at retained
  exact success.fresh retained

end RegexRel.SourceMatch.Trust.NativeCoexistClassFacts14
