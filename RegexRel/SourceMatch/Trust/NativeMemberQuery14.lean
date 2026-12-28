module

public import RegexRel.SourceMatch.Trust.NativeMemberHistory14

/-! The byte-level partition loop on a live parent. Repeated queries run
in the same registry. The witness for retirement names the issued token,
including the second indexing child when the partition point is positive. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeMemberQuery14

open NativeDomainOwners14 (State)
open NativeLoan14 (Pointer Place)
open NativeSuffix14 (Fence)
open NativeFrameGuard14 (LiveShared)
open NativeSharedState14 (readShared)
open NativeHistory14 (Expired Future)
open MirNormalization14 (project)
open NativeMemberHistory14 (advanced)
open RustIntervals (Normalized test partitionPoint)

structure Ready (s : State) (places : List Place) (limit : Nat)
    (ptr : Pointer) (rows : List Interval) : Prop where
  heap : NativeHeapGuard14.Valid s.bytes s.owners places
  fence : Fence s.bytes s.owners places limit
  member : ptr.place ∈ places
  active : LiveShared s.owners ptr
  read : (readShared s.bytes s.owners ptr).map (List.map project) = some rows
  normalized : Normalized rows

def count (rows : List Interval) (letter : Scalar) :=
  if partitionPoint rows letter.val = 0 then 1 else 2

def child (ptr : Pointer) (token : Nat) : Pointer := ⟨ptr.place,⟨token,.shared⟩⟩

structure Done (s t : State) (ptr : Pointer) (n : Nat) : Prop where
  bytes : t.bytes = s.bytes
  counter : t.owners.nextId = s.owners.nextId
  future : Future s.owners t.owners
  retired : ∃ a, s.owners.atAddress ptr.place.address = some a ∧
    t.owners.atAddress ptr.place.address = some (advanced a n) ∧
    ∀ i, i < n → Expired t.owners (child ptr (a.nextLoan+i))
  frame : ∀ address, address ≠ ptr.place.address →
    t.owners.atAddress address = s.owners.atAddress address
  loans : ∀ q, LiveShared s.owners q →
    LiveShared t.owners q ∧ readShared t.bytes t.owners q = readShared s.bytes s.owners q

def query (s : State) (ptr : Pointer) (letter : Scalar) : Option (Bool × State) := do
  let (b,m) ← NativePartition14.contains s.bytes s.owners ptr.place.address ptr letter
  return (b,⟨s.bytes,m⟩)

variable {s : State} {places : List Place} {limit : Nat} {ptr : Pointer} {rows : List Interval}

theorem one (ready : Ready s places limit ptr rows) (letter : Scalar) :
    ∃ t, query s ptr letter = some (test rows letter,t) ∧
      Ready t places limit ptr rows ∧ Done s t ptr (count rows letter) := by
  obtain ⟨a,located,found,identity,_,region,payload⟩ := ready.active.locate
  have value := ready.read
  cases loaded : readShared s.bytes s.owners ptr with
  | none => rw [loaded] at value; contradiction
  | some words =>
    rw [loaded,Option.map_some] at value
    have actual : NativeSet14.read s.bytes region (NativeMember14.view ptr) = some words := by
      simpa [NativeSharedState14.readShared,ready.active.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using loaded
    have norm := ready.normalized
    rw [← Option.some.inj value] at norm
    have response := NativePartition14.contains_exact letter located payload actual norm
    rw [Option.some.inj value] at response
    let n := count rows letter
    let t : State := ⟨s.bytes,NativeMember14.resumed s.owners ptr.place.address a n⟩
    have active (q : Pointer) (live : LiveShared s.owners q) :
        LiveShared t.owners q ∧ readShared t.bytes t.owners q = readShared s.bytes s.owners q := by
      have later : LiveShared t.owners q := NativeMemberHistory14.parent found n live
      refine ⟨later,?_⟩
      rw [NativeSharedState14.readShared_eq later,NativeSharedState14.readShared_eq live]
      simp only [NativeNormalize14.read,t,NativeMemberHistory14.regions found]
    obtain ⟨alive,same⟩ := active ptr ready.active
    refine ⟨t,by simp [query,response,t,n,count],
      ⟨NativeMemberHistory14.heap ready.heap found n,NativeMemberHistory14.fence ready.fence found n,
        ready.member,alive,by rw [same,ready.read],ready.normalized⟩,
      ⟨rfl,rfl,NativeMemberHistory14.future found n,⟨a,found,NativeLoan14.store_here _ _ _,?_⟩,
        fun _ ne => NativeLoan14.store_elsewhere _ _ _ _ ne,active⟩⟩
    intro i lt
    have h := NativeMemberHistory14.expired ready.heap.registry found n i lt
    rw [identity] at h
    exact h

def many (ptr : Pointer) : State → List Scalar → Option (List Bool × State)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (b,t) ← query s ptr x
    let (bs,u) ← many ptr t xs
    return (b::bs,u)

def issued (rows : List Interval) (letters : List Scalar) := (letters.map (count rows)).sum

theorem repeated (ready : Ready s places limit ptr rows) (letters : List Scalar) :
    ∃ t, many ptr s letters = some (letters.map (test rows),t) ∧
      Ready t places limit ptr rows ∧ Done s t ptr (issued rows letters) := by
  induction letters generalizing s with
  | nil =>
    obtain ⟨a,_,found,_⟩ := ready.active.locate
    exact ⟨s,rfl,ready,⟨rfl,rfl,Future.refl _,⟨a,found,found,fun i hi => by simp [issued] at hi⟩,
      fun _ _ => rfl,fun q live => ⟨live,rfl⟩⟩⟩
  | cons x xs ih =>
    obtain ⟨t,first,good,step⟩ := one ready x
    obtain ⟨u,later,last,rest⟩ := ih good
    refine ⟨u,by simp [many,first,later],last,⟨rest.bytes.trans step.bytes,
      rest.counter.trans step.counter,step.future.trans rest.future,?_,
      fun j ne => (rest.frame j ne).trans (step.frame j ne),?_⟩⟩
    · obtain ⟨a,found,middle,early⟩ := step.retired
      obtain ⟨b,original,final,late⟩ := rest.retired
      cases Option.some.inj (middle.symm.trans original)
      rw [show issued rows (x::xs) = count rows x + issued rows xs by simp [issued]]
      refine ⟨a,found,by simpa [advanced,Nat.add_assoc] using final,?_⟩
      intro i hi
      by_cases prior : i < count rows x
      · exact (early i prior).later rest.future
      · have h := late (i-count rows x) (by omega)
        unfold advanced at h
        simpa only [show a.nextLoan+count rows x+(i-count rows x) = a.nextLoan+i by omega] using h
    · intro q old
      obtain ⟨a,b⟩ := step.loans q old
      obtain ⟨d,e⟩ := rest.loans q a
      exact ⟨d,e.trans b⟩

end RegexRel.SourceMatch.Trust.NativeMemberQuery14
