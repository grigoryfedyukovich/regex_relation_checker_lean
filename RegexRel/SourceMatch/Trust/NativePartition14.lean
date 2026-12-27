module

public import RegexRel.SourceMatch.Partition
public import RegexRel.SourceMatch.Trust.NativeArenaLoans14

/-! A byte-indexed realization of the E3 partition-point contract.
The machine selects each midpoint using UInt64 arithmetic. Each selected
address is loaded from the receiver's actual heap, with its bit obtained
by running the captured interval-start comparison. The library contract
allows any implementation returning the same cut. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePartition14
open MirIntervalBytes14 (Heap readInterval)
open MirNormalization14 (WordInterval project)
open NativeSet14 (Region View)
open NativeMember14 (Memory withField indexUpper view)
open NativeLoan14 (Pointer locateLoan)
open MirLookup14 (entry Usize)
open Partition (Probe ReadsCut Run ValidRead machine)

def probe (bytes : Heap) (base len : Nat) (frame : MirLookup14.Locals) : Probe :=
  fun i => do
    if i.toNat < len then
      let x ← readInterval bytes (base+8*i.toNat)
      MirLookup14.predicate frame 3 x
    else none

theorem out_of_bounds {len : Nat} (bytes : Heap) (base : Nat) (frame : MirLookup14.Locals)
    (i : UInt64) (bad : len ≤ i.toNat) : probe bytes base len frame i = none := by
  simp [probe,Nat.not_lt.mpr bad]

theorem no_read {bytes : Heap} (base len : Nat) (frame : MirLookup14.Locals) (i : UInt64)
    (missing : readInterval bytes (base+8*i.toNat) = none) :
    probe bytes base len frame i = none := by
  unfold probe
  split <;> simp [missing]

theorem probe_eq {bytes r p xs} (ref : MirBorrow14.Ref) (c : Scalar)
    (read : NativeSet14.read bytes r p = some xs) (i : UInt64) (hi : i.toNat < xs.length) :
    probe bytes r.data xs.length (entry c ref) i =
      some (Partition.predicate c (project xs[i.toNat])) := by
  have addr := NativeSet14.item read (List.getElem?_eq_getElem hi)
  have captured : entry c ref 3 = some (.word (MirInterval14.scalarWord c)) := by simp [entry]
  simp only [probe,hi,↓reduceIte,addr,Bind.bind,Option.bind_some,
    MirLookup14.predicate_exact _ _ _ _ captured,Partition.predicate_eq]
  rfl

theorem cuts {bytes r p xs} (ref : MirBorrow14.Ref) (c : Scalar)
    (read : NativeSet14.read bytes r p = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    ReadsCut (probe bytes r.data xs.length (entry c ref)) xs.length
      (RustIntervals.partitionPoint (xs.map project) c.val) := by
  intro i hi
  rw [probe_eq ref c read i hi]
  let set : RustAstAdapter.CheckedSet := ⟨xs.map project,norm.wellFormed,norm.separated⟩
  have h := (Partition.cut_spec set c).partition i.toNat (by simpa [set])
  dsimp only [set] at h
  rw [List.getElem_map] at h
  exact congrArg some h

def scan (bytes : Heap) (r : Region) (p : View) (frame : MirLookup14.Locals) : Option Run := do
  let header ← VecHeader14.read bytes p.header
  if NativeSet14.current r p ∧ header = NativeSet14.descriptor r header.len then
    machine (probe bytes header.data header.len frame) header.len.toUInt64
  else none

theorem scan_exact {bytes r p xs} (ref : MirBorrow14.Ref) (c : Scalar)
    (read : NativeSet14.read bytes r p = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    ∃ result, scan bytes r p (entry c ref) = some result ∧
      result.slot.toNat = RustIntervals.partitionPoint (xs.map project) c.val ∧
      (∀ e ∈ result.reads, ValidRead (probe bytes r.data xs.length (entry c ref)) xs.length
        result.slot.toNat e) ∧ result.reads.length ≤ 61 := by
  have cut := cuts ref c read norm
  obtain ⟨cur,header,legal,_⟩ := NativeSet14.read_spec read
  have cap : xs.length ≤ r.capacity := legal.1
  have bound : 8*r.capacity < 2^63 := legal.2.2.2.1
  have limit := RustIntervals.partitionPoint_le (xs.map project) c.val
  rw [List.length_map] at limit
  obtain ⟨res,ran,k,valid,_⟩ := Partition.machine_correct cut (by omega) limit
  refine ⟨res,?_,k,by rw [k];exact valid,Partition.interval_budget cut (by omega) limit ran⟩
  simp [scan,header,cur,NativeSet14.descriptor,ran]

def slot (r : Run) : Usize := ⟨r.slot.toNat, r.slot.toNat_lt⟩

theorem same_cut {bytes r p xs} (ref : MirBorrow14.Ref) (c : Scalar)
    (read : NativeSet14.read bytes r p = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    (scan bytes r p (entry c ref)).map slot = MirLookup14.partitionWord (entry c ref) xs := by
  obtain ⟨trace,ok,k,_⟩ := scan_exact ref c read norm
  obtain ⟨n,done,eq⟩ := MirLookup14.partition_word_exact c ref xs
    (by have := NativeSet14.width read; omega)
  rw [ok,done,Option.map_some]
  exact congrArg some (Fin.ext (k.trans eq.symm))

def contains (bytes : Heap) (m : Memory) (address : Nat) (parent : Pointer)
    (c : Scalar) : Option (Bool × Memory) := do
  let f := entry c (NativeLoan14.projectRef parent)
  let (n,after) ← withField bytes m address parent fun r _ =>
    (scan bytes r (view parent) f).map slot
  if n.val = 0 then return (false,after)
  else
    let .word w ← f 3 | none
    withField bytes after address parent fun r xs =>
      (indexUpper bytes r xs (n.val-1)).map fun hi => decide (hi.val ≥ w.val)

theorem contains_eq {bytes : Heap} {m : Memory} {address parent a r xs} (c : Scalar)
    (live : locateLoan m address parent = some a) (init : a.payload = some r)
    (read : NativeSet14.read bytes r (view parent) = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    contains bytes m address parent c = NativeMember14.contains bytes m address parent c := by
  let f := entry c (NativeLoan14.projectRef parent)
  have swap : withField bytes m address parent (fun r _ => (scan bytes r (view parent) f).map slot) =
      withField bytes m address parent (fun _ ys => MirLookup14.partitionWord f ys) := by
    rw [NativeMember14.withField_exact live init read,NativeMember14.withField_exact live init read]
    rw [same_cut _ _ read norm]
  dsimp only [f] at swap
  dsimp only [contains,NativeMember14.contains]
  rw [swap]
  rfl

theorem contains_exact {bytes : Heap} {m : Memory} {address parent a r xs} (c : Scalar)
    (live : locateLoan m address parent = some a) (init : a.payload = some r)
    (read : NativeSet14.read bytes r (view parent) = some xs)
    (norm : RustIntervals.Normalized (xs.map project)) :
    contains bytes m address parent c = some (RustIntervals.test (xs.map project) c,
      NativeMember14.resumed m address a
        (if RustIntervals.partitionPoint (xs.map project) c.val = 0 then 1 else 2)) := by
  rw [contains_eq c live init read norm,NativeMember14.contains_exact c live init read]

theorem arena_query {space xs ys} (c : Scalar)
    (allowed : NativeArena14.ok space xs ys) (norm : RustIntervals.Normalized (xs.map project)) :
    let m := NativeArenaLoans14.live space
    let ptr := NativeArenaLoans14.lp space
    ∃ mem after, NativeArena14.init space xs ys = some mem ∧
      contains mem m 8 ptr c = some (RustIntervals.test (xs.map project) c,after) ∧
      NativeLoan14.read after 8 ptr = some space.first ∧
      NativeLoan14.read after 32 (NativeArenaLoans14.rp space) = some space.second := by
  obtain ⟨mem,init,left,_,_⟩ := NativeArena14.init_exact allowed
  have active : locateLoan (NativeArenaLoans14.live space) 8 (NativeArenaLoans14.lp space) =
      some (NativeLoan14.push (NativeArenaLoans14.owner space.first) .shared) := rfl
  refine ⟨mem,_,init,contains_exact c active rfl left norm,?_,?_⟩ <;> rfl

end RegexRel.SourceMatch.Trust.NativePartition14
