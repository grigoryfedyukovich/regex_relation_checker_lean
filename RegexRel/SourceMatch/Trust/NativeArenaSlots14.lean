module

public import RegexRel.SourceMatch.Trust.NativePartition14
public import RegexRel.SourceMatch.Trust.NativeMerge14
public import RegexRel.SourceMatch.Trust.NativeSetCall14

/-! Instantiate binary operands and their return reservation from a single
capacity layout. No caller-supplied load, register or disjointness proof
is needed for this instance. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeArenaSlots14
open NativeArena14 (Space l r d)
open NativeArenaLoans14 (lp rp live dest)
open NativeDomain14 (Slot fetch apart)
open MirNormalization14 (WordInterval project)
open NativeTransfer14 (receiver destination)
open MirIntervalBytes14 (Heap)
open NativeBinary14 (separate disjoint)

def first (s : Space) : Slot := ⟨s.first,l⟩
def second (s : Space) : Slot := ⟨s.second,r⟩
def result (s : Space) : Slot := ⟨s.output,d⟩

theorem handles (s : Space) :
    receiver (live s) (lp s) = some (first s) ∧ receiver (live s) (rp s) = some (second s) ∧
    destination (live s) dest = some (result s) := by
  exact ⟨rfl,rfl,rfl⟩

theorem separated (s : Space) :
    apart (first s) (second s) ∧ apart (first s) (result s) ∧ apart (second s) (result s) := by
  simp [apart,first,second,result,separate,disjoint,Space.first,Space.second,Space.output,l,r,d]
  omega

theorem sources {s xs ys} (allowed : NativeArena14.ok s xs ys) :
    ∃ mem, NativeArena14.init s xs ys = some mem ∧ fetch mem (first s) = some xs ∧
      fetch mem (second s) = some ys ∧ NativeSet14.Ready mem s.output d s.result ∧
      apart (first s) (second s) ∧ apart (first s) (result s) ∧ apart (second s) (result s) := by
  obtain ⟨mem,a,b,c,h⟩ := NativeArena14.init_exact allowed
  exact ⟨mem,a,b,c,h,separated s⟩

/-- Reserve for the input lengths, including cases where merging will
decrease the length. Bind both loans before selecting the output. -/
def join (s : Space) (xs ys : List WordInterval) : Option (Heap × NativeNormalize14.Memory) := do
  let bytes ← NativeArena14.init s xs ys
  let (x,y,z,m) ← NativeArenaLoans14.prepare s
  let a ← receiver m x
  let b ← receiver m y
  let dst ← destination m z
  let out ← NativeMerge14.union bytes a b dst
  let one ← NativeLoan14.release m y.place.address y
  let after ← NativeLoan14.release one x.place.address x
  return (out,after)

theorem join_exact {s xs ys} (code : CharsetAdmission12.Program)
    (allowed : NativeArena14.ok s xs ys) (room : xs.length+ys.length ≤ s.result) :
    ∃ out m zs, join s xs ys = some (out,m) ∧ NativeLoan14.IdsValid m ∧
      NativeLoan14.read m 8 (lp s) = none ∧ NativeLoan14.read m 32 (rp s) = none ∧
      NativeNormalize14.read out m NativeArenaLoans14.left = some xs ∧
      NativeNormalize14.read out m NativeArenaLoans14.right = some ys ∧
      NativeNormalize14.read out m dest = some zs ∧
      code.union.val.run (xs.map project) (ys.map project) = some (.ok (zs.map project)) := by
  obtain ⟨mem,start,ha,hb,v,_,ad,bd⟩ := sources allowed
  obtain ⟨lock,_⟩ := NativeArenaLoans14.prepare_exact s
  obtain ⟨a,b,c⟩ := handles s
  obtain ⟨out,zs,exec,read,eq⟩ :=
    NativeMerge14.union_exact code ha hb ⟨ad,bd⟩ (NativeArena14.less v room)
  obtain ⟨m,done,valid,la,lb,ra,rb,rd⟩ := NativeArenaLoans14.close_exact s
  have left := NativeBinary14.preserved (NativeMerge14.union_frame exec) ad ha
  have right := NativeBinary14.preserved (NativeMerge14.union_frame exec) bd hb
  refine ⟨out,m,zs,?_,valid,la,lb,?_,?_,?_,eq⟩
  · simp only [join,start,lock,Bind.bind,Option.bind_some,a,b,c,exec]
    simp only [NativeArenaLoans14.close,Bind.bind] at done
    obtain ⟨h,one,two⟩ := Option.bind_eq_some_iff.mp done
    change (NativeLoan14.release (live s) 32 (rp s)).bind _ = _
    rw [one]
    change (NativeLoan14.release h 8 (lp s)).bind _ = _
    rw [two]
    rfl
  · rw [NativeNormalize14.read,ra]
    exact left
  · rw [NativeNormalize14.read,rb]
    exact right
  · rw [NativeNormalize14.read,rd]
    exact read

theorem short {s xs ys} (allowed : NativeArena14.ok s xs ys)
    (small : s.result < xs.length+ys.length) : join s xs ys = none := by
  obtain ⟨mem,start,ha,hb,_⟩ := sources allowed
  obtain ⟨lock,_⟩ := NativeArenaLoans14.prepare_exact s
  obtain ⟨a,b,c⟩ := handles s
  have no := NativeMerge14.reservation (d := result s) ha hb small
  simp [join,start,lock,a,b,c,no]

end RegexRel.SourceMatch.Trust.NativeArenaSlots14
