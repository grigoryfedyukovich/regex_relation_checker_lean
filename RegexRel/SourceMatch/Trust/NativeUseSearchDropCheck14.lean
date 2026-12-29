module

public import RegexRel.SourceMatch.Trust.NativeUseSearchActivationCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchScratch14

/-! Verify that representative scratch can be retired using the
    original pointer and capacity words and the bounds of all
    tracked reservations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDropCheck14

open MirIntervalBytes14 (readBytes)
open NativeLoan14 (place)
open NativeNormalize14 (registered)
open NativeParserStore14 (Arena)
open NativeUseSearchBootCheck14 (below contained_below)
open NativeUseSearchDrive14 (Context Cursor scanned)
open NativeUseSearchLayoutCheck14 (Covered)
open NativeUseSearchRegister14 (StateByte)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open VecHeader14 (encodeWord)

def check (a : Arena) (mark base capacity : Nat) : Bool :=
  decide (mark ≤ base) && decide (base+32+4*capacity = a.limit) &&
    decide (base+32 < 2^64) && decide (capacity < 2^64) &&
    decide (readBytes a.u.bytes base 8 = some (encodeWord (base+32))) &&
    decide (readBytes a.u.bytes (base+16) 8 = some (encodeWord capacity)) &&
    below mark (NativeUseSearchReadCheck14.owned a.u a.kept)

theorem scratch {a : Arena} {mark base capacity : Nat} (valid : a.Valid)
    (checked : check a mark base capacity = true) : NativeUseSearchDrop14.Scratch a mark base capacity := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨low,high⟩,dataWidth⟩,sizeWidth⟩,buffer⟩,count⟩,owners⟩ := checked
  have inside (owner : NativeLoan14.Place) (member : owner ∈ a.kept)
      (r : NativeSet14.Region) (seen : registered a.u.owners owner = some r) :
      owner.address+24 ≤ mark ∧ r.data+8*r.capacity ≤ mark := by
    have has (base size : Nat) (span : (⟨base,size⟩ : NativeUseSearchLayoutCheck14.Range) ∈
        [⟨owner.address,24⟩,⟨r.data,8*r.capacity⟩]) : base+size ≤ mark := by
      have chosen : (⟨base,size⟩ : NativeUseSearchLayoutCheck14.Range) ∈ NativeUseSearchReadCheck14.owned a.u a.kept :=
        List.mem_flatMap.mpr ⟨owner,member,by simpa [seen] using span⟩
      exact of_decide_eq_true (List.all_eq_true.mp owners _ chosen)
    exact ⟨has owner.address 24 (by simp),has r.data (8*r.capacity) (by simp)⟩
  refine ⟨⟨buffer,dataWidth⟩,⟨count,sizeWidth⟩,low,high,?_,inside⟩
  intro p atMark
  cases located : a.u.owners.atAddress p with
  | none => rfl
  | some allocation =>
    have tracked := valid.exact.slot located
    obtain ⟨r,_,reg,_⟩ := valid.heap.live _ tracked
    have impossible := (inside (place p allocation) tracked r reg).1
    change p+24 ≤ mark at impossible
    omega

def kept (s : NativeDomainOwners14.State) (l : NativeUseSearchAttempt14.Layout)
    (q : NativeUseSearchQueue14.Descriptor) (addresses : List Nat) (query : Query) :
    List NativeUseSearchLayoutCheck14.Range :=
  NativeUseSearchWriteCheck14.storeRegions s l.storage q addresses query ++ [⟨l.generated,8⟩]

theorem cleanup {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {arena : Arena} {physical : NativeUseSearchScan14.Report}
    {capacity : Nat}
    (valid : (NativeJointScoped14.replace arena (scanned physical).state).Valid)
    (checked : check (NativeJointScoped14.replace arena (scanned physical).state) before.arena.limit
      (NativeUseCapture14.address (before.popped current).arena) capacity = true)
    (frame : ∀ q logical letters,
      NativeUseSearchScanPlan14.CursorAt (NativeUseSearchExpandPlan14.scanContext ctx before current)
        (scanned physical) q logical letters →
      below before.arena.limit (kept (scanned physical).state ctx.scan.layout q (scanned physical).addresses query) = true) :
    NativeUseSearchExpandPlan14.Cleanup ctx before current arena physical := by
  refine ⟨valid,⟨capacity,scratch valid checked⟩,?_⟩
  intro q logical letters snapshot p needed
  apply contained_below (frame q logical letters snapshot)
  rcases needed with store | ⟨lo,hi⟩
  · obtain ⟨r,member,contains⟩ := NativeUseSearchWriteCheck14.store_covered (Or.inl store)
    exact ⟨r,List.mem_append_left _ member,contains⟩
  · exact ⟨⟨ctx.scan.layout.generated,8⟩,List.mem_append_right _ (by simp),lo,hi⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchDropCheck14
