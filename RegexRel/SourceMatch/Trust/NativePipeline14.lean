module

public import RegexRel.SourceMatch.Trust.NativeNormalize14
public import RegexRel.SourceMatch.Trust.NativeMember14

/-! The native normalizer publishes the owning result that supplies the
receiver of the pinned membership call. A shared borrow encloses the
lookup and its two child-borrow paths. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePipeline14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open NativeLoan14 (Allocation Place locate locateLoan issue push store release)
open NativeNormalize14 (Memory view)
open NativeSet14 (Region)

def lookup (bytes : Heap) (m : Memory) (p : Place) (c : Scalar) : Option (Bool × Memory) := do
  let (parent,locked) ← NativeLoan14.borrow m p.address p .shared
  let (answer,resumed) ← NativeMember14.contains bytes locked p.address parent c
  let after ← release resumed p.address parent
  return (answer,after)

theorem lookup_exact {bytes m p a r items} (c : Scalar)
    (found : locate m p.address p = some a) (unborrowed : a.stack = [])
    (payload : a.payload = some r) (decoded : NativeSet14.read bytes r (view p) = some items) :
    ∃ after, lookup bytes m p c = some (RustIntervals.test (items.map project) c,after) ∧
      after.nextId = m.nextId ∧ NativeLoan14.PreservesElsewhere m after p.address ∧
      ∃ final, locate after p.address p = some final ∧ final.stack = [] ∧ final.payload = some r := by
  let parent := issue p.address a .shared
  let locked := store m p.address (some (push a .shared))
  let count := if RustIntervals.partitionPoint (items.map project) c.val = 0 then 1 else 2
  let final := {a with nextLoan := a.nextLoan+1+count, stack := []}
  have matching := (NativeLoan14.locate_sound found).2
  have borrowStep : NativeLoan14.borrow m p.address p .shared = some (parent,locked) := by
    simp [NativeLoan14.borrow,found,unborrowed,payload,parent,locked]
  have activeParent : locateLoan locked p.address parent = some (push a .shared) := by
    simp [locateLoan,locate,parent,locked,issue,push,NativeLoan14.place]
  have parentView : NativeMember14.view parent = view p := by
    simp [parent,issue,matching,NativeMember14.view,view]
  have containsStep := NativeMember14.contains_exact c activeParent
    (show (push a .shared).payload = some r from payload)
    (show NativeSet14.read bytes r (NativeMember14.view parent) = some items by
      rw [parentView]; exact decoded)
  change NativeMember14.contains bytes locked p.address parent c =
    some (RustIntervals.test (items.map project) c,
      NativeMember14.resumed locked p.address (push a .shared) count) at containsStep
  have releaseStep :
      release (NativeMember14.resumed locked p.address (push a .shared) count) p.address parent =
        some (store m p.address (some final)) := by
    simp [NativeMember14.resumed,release,locateLoan,locate,parent,locked,issue,push,
      NativeLoan14.place,unborrowed,final,NativeLoan14.store_overwrite]
  refine ⟨store m p.address (some final),?_,rfl,fun q other => NativeLoan14.store_elsewhere _ _ _ _ other,
    final,?_,rfl,payload⟩
  · simp [lookup,borrowStep,containsStep,releaseStep]
  · have matchFinal : NativeLoan14.place p.address final = p := matching
    simp [locate,matchFinal]

/-- Normalize and perform membership on the result published at the
    same destination place. The returned heap is the normalizer's heap. -/
def run (bytes : Heap) (m : Memory) (src dst : Place) (c : Scalar) :
    Option (Bool × Heap × Memory) := do
  let (normalized,owned) ← NativeNormalize14.run bytes m src dst
  let (answer,after) ← lookup normalized owned dst c
  return (answer,normalized,after)

theorem exact {bytes m src dst normalized owned items} (c : Scalar)
    (normalizedStep : NativeNormalize14.run bytes m src dst = some (normalized,owned))
    (input : NativeNormalize14.read bytes m src = some items)
    (ordered : ∀ i ∈ items, i.lo.val ≤ i.hi.val) :
    ∃ answer after, run bytes m src dst c = some (answer,normalized,after) ∧
      NativeNormalize14.read normalized after src = none ∧
      (answer = true ↔ RustCharsetNormalize.NumericMember (items.map project) c.val) := by
  obtain ⟨a,b,sr,dr,actual,r,source,destination,sourcePayload,destPayload,
    sep,sourceFree,destFree,decoded,room,computed,published,freed⟩ :=
    NativeNormalize14.run_spec normalizedStep
  obtain ⟨value,readback,norm,preserves⟩ :=
    NativeNormalize14.representation normalizedStep input ordered
  obtain ⟨_,retired,_,frame⟩ := NativeLoan14.free_spec freed
  have distinct := NativeNormalize14.separate_headers sep
  have destFound : locate owned dst.address dst = some b := by
    obtain ⟨found,same⟩ := NativeLoan14.locate_sound destination
    simp [locate,frame dst.address distinct,found,same]
  have destDecoded : NativeSet14.read normalized dr (view dst) = some value := by
    simpa [NativeNormalize14.read,NativeNormalize14.registered,destFound,destPayload] using readback
  obtain ⟨after,lookupStep,_,unaffected,_⟩ := lookup_exact c destFound destFree destPayload destDecoded
  refine ⟨RustIntervals.test (value.map project) c,after,by simp [run,normalizedStep,lookupStep],?_,?_⟩
  · simp [NativeNormalize14.read,NativeNormalize14.registered,locate,
      unaffected src.address distinct.symm,retired]
  · rw [RustIntervals.test,RustIntervals.containsRaw_iff _ _ norm.wellFormed norm.separated]
    exact preserves c.val

theorem succeeds {bytes m src dst a b sr dr items} (c : Scalar)
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (sep : NativeNormalize14.separate src dst sr dr)
    (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (ready : NativeSet14.Ready (NativeNormalize14.clear bytes src sr) dr (view dst) items.length)
    (ordered : ∀ i ∈ items, i.lo.val ≤ i.hi.val) :
    ∃ answer normalized after, run bytes m src dst c = some (answer,normalized,after) ∧
      NativeNormalize14.read normalized after src = none ∧
      (answer = true ↔ RustCharsetNormalize.NumericMember (items.map project) c.val) := by
  obtain ⟨normalized,owned,normalizedStep⟩ :=
    NativeNormalize14.succeeds source destination sourceRegion destinationRegion sep
      sourceFree destinationFree decoded ready
  have input : NativeNormalize14.read bytes m src = some items := by
    simp [NativeNormalize14.read,NativeNormalize14.registered,source,sourceRegion,decoded]
  obtain ⟨answer,after,ran,retired,member⟩ := exact c normalizedStep input ordered
  exact ⟨answer,normalized,after,ran,retired,member⟩

structure Image (rows : List String) where
  normalize : NativeNormalize14.Image rows
  member : NativeMember14.Image rows

def load (rows : List String) : Option (Image rows) := do
  let normalize ← NativeNormalize14.load rows
  let member ← NativeMember14.load rows
  return ⟨normalize,member⟩

theorem Image.execution (im : Image rows) {bytes m src dst normalized owned items} (c : Scalar)
    (normalizedStep : NativeNormalize14.run bytes m src dst = some (normalized,owned))
    (input : NativeNormalize14.read bytes m src = some items)
    (ordered : ∀ i ∈ items, i.lo.val ≤ i.hi.val) :
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
    MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.lookup ∧
    MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.callback ∧
    ∃ answer after, run bytes m src dst c = some (answer,normalized,after) ∧
      NativeNormalize14.read normalized after src = none ∧
      (answer = true ↔ RustCharsetNormalize.NumericMember (items.map project) c.val) := by
  obtain ⟨normalizer,key,_,_⟩ := NativeNormalize14.Image.execution im.normalize normalizedStep
  exact ⟨normalizer,key,im.member.lookup.bound _ (by simp [MirLookupAdmission14.templates]),
    im.member.lookup.bound _ (by simp [MirLookupAdmission14.templates]),exact c normalizedStep input ordered⟩

end RegexRel.SourceMatch.Trust.NativePipeline14
