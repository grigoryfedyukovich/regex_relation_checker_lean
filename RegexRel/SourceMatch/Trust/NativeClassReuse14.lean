module

public import RegexRel.SourceMatch.Trust.NativeClassSurvivors14
public import RegexRel.SourceMatch.Trust.NativeMember14

/-! Carry the returned owner into a later parser frame. The result is
borrowed on its real registry and stays live during a second class.
The old stack is local to the first call. Only a new frame is supplied. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassReuse14

open NativeClassReplay14 (Caller Ready Image)
open NativeClassEnd14 (ReturnedClass)
open NativeClassDeliver14 (Delivered)
open NativeClassScan14 (InputCell)
open NativeClassOutcome14 (Reached)
open NativeClassSurvivors14 (state Restored)
open NativeClassTail14 (vacant)
open NativeClassReserve14 (quick)
open NativeLoan14 (Pointer)
open NativeSharedState14 (readShared)
open NativeFrameGuard14 (LiveShared)
open NativeFrame14 (Region)
open MirNormalization14 (project)
open MirPaid14 (Meter)
open MirCursor14 (Cursor)
open MirBorrow14 (read Ref)
open MirCursorModel14 (Related)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

def hold (c : Caller) (d : Delivered) (cap : Nat) (f : Region) : Option (Pointer × Caller) := do
  let s := d.out.state
  let (ptr,m) ← NativeLoan14.borrow s.owners d.result.address d.result .shared
  return (ptr,⟨cap,f,fun _ => .vacant,fun _ => .vacant,⟨s.bytes,m⟩,d.result :: c.kept,d.limit⟩)

structure Held (c : Caller) (d : Delivered) (ptr : Pointer) (next : Caller) : Prop where
  ready : Ready next
  slots : vacant next
  live : LiveShared next.u.owners ptr
  place : ptr.place = d.result
  kept : next.kept = d.result :: c.kept
  bytes : next.u.bytes = d.out.state.bytes
  limit : next.limit = d.limit
  count : next.u.owners.nextId = d.out.state.owners.nextId
  future : NativeHistory14.Future c.u.owners next.u.owners
  view : (readShared next.u.bytes next.u.owners ptr).map (List.map project) = d.out.state.read d.result

variable {raw : ByteArray} {manifest : String} {im : Image raw manifest} {a : Address} {r : Ref}
  {start owner : Nat} {c : Caller} {m : Meter} {input : String} {mode : Alphabet}
  {last : InputCell} {stop : Nat} {d : Delivered}

theorem available (history : Reached im m a r start owner c input mode (.ok last stop d))
    {cap : Nat} {f : Region} (fit : f.within cap) (slots : 95 ≤ f.slots) :
    ∃ ptr next, hold c d cap f = some (ptr,next) ∧ Held c d ptr next := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,post⟩ := history
  obtain ⟨ptr,after,ran,borrowed⟩ := NativeAlphabetHeld14.borrow_owned (s := d.out.state)
    post.owned post.heap post.fence (by simp)
  let next : Caller := ⟨cap,f,fun _ => .vacant,fun _ => .vacant,⟨d.out.state.bytes,after⟩,
    d.result :: c.kept,d.limit⟩
  refine ⟨ptr,next,by simp [hold,ran,next],⟨⟨⟨fit,slots,rfl,fun _ _ _ => rfl⟩,
    ⟨rfl,rfl⟩,borrowed.heap,borrowed.fence⟩,fun _ _ => rfl,borrowed.live,borrowed.place,
    rfl,rfl,rfl,borrowed.counter,post.future.trans borrowed.future,?_⟩⟩
  exact (congrArg (Option.map (List.map project)) borrowed.read).trans
    (NativeDomainOwners14.State.read_words _ _).symm

theorem later {ptr : Pointer} {next : Caller} (held : Held c d ptr next)
    (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start owner : Nat)
    (cell : InputCell) (s : Cursor Policy)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick next.limit (s.input.toList.length+1) < 2^63) {result : ReturnedClass}
    (ran : (NativeClassParser14.run im m a r start owner cell next).output = .ok (some result)) :
    Restored next result ∧ NativeHistory14.Future c.u.owners (state result).owners ∧
    LiveShared (state result).owners ptr ∧
      (readShared (state result).bytes (state result).owners ptr).map (List.map project) =
        d.out.state.read d.result := by
  have member : ptr.place ∈ next.kept := by rw [held.kept,held.place]; simp
  obtain ⟨restored,active,same⟩ := NativeClassSurvivors14.shared im a r start owner cell m next
    held.ready held.slots live exclusive related width position space ran member held.live
  exact ⟨restored,held.future.trans restored.future,active,by rw [same,held.view]⟩

theorem access {s : NativeDomainOwners14.State} {ptr : Pointer} {rows : List Interval}
    (live : LiveShared s.owners ptr)
    (value : (readShared s.bytes s.owners ptr).map (List.map project) = some rows)
    (letter : Scalar) :
    ∃ allocation, s.owners.atAddress ptr.place.address = some allocation ∧
      NativeMember14.contains s.bytes s.owners ptr.place.address ptr letter =
        some (RustIntervals.test rows letter,NativeMember14.resumed s.owners ptr.place.address allocation
          (if RustIntervals.partitionPoint rows letter.val = 0 then 1 else 2)) := by
  obtain ⟨a,located,found,_,_,region,payload⟩ := live.locate
  cases loaded : readShared s.bytes s.owners ptr with
  | none => rw [loaded] at value; contradiction
  | some words =>
    rw [loaded,Option.map_some] at value
    have actual : NativeSet14.read s.bytes region (NativeMember14.view ptr) = some words := by
      simpa [NativeSharedState14.readShared,live.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using loaded
    rw [← Option.some.inj value]
    exact ⟨a,found,NativeMember14.contains_exact letter located payload actual⟩

end RegexRel.SourceMatch.Trust.NativeClassReuse14
