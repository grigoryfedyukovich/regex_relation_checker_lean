module

public import RegexRel.SourceMatch.Trust.NativeUseSlice14
public import RegexRel.SourceMatch.Trust.NativeJointRestore14
public import RegexRel.SourceMatch.Trust.Representatives

/-! Repeated calls to CharSet::intervals from alphabet_boundaries. A
projection may appear more than once. The slice and its parent loan
end before borrowing the next projection, so aliases in the input list
do not require distinct allocation identities. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseBoundary14

open NativeLoan14 (Place Pointer borrow)
open NativeDomainOwners14 (State releaseLocal)
open NativeParserStore14 (Arena)
open NativeJointScoped14 (replace Back closing)
open NativeUseBorrow14 (Restored)
open NativeClassEntry14 (Owned)
open NativeFrameGuard14 (LiveShared)
open NativeSharedState14 (readShared)
open NativeNormalize14 (registered)
open NativeUseSlice14 (words Value)
open RustAstAdapter (CheckedSet)
open RustNfaArena (labelAdmitted)
open MirNormalization14 (WordInterval project)

structure Label (a : Arena) (p : Place) (x : CheckedSet) : Prop where
  member : p ∈ a.kept
  owned : Owned a.u.owners p
  loaded : a.u.read p = some x.val
  normalized : RustIntervals.Normalized x.val
  fits : labelAdmitted x = true

inductive Labels (a : Arena) : List Place → List CheckedSet → Prop
  | nil : Labels a [] []
  | cons {p x ps xs} : Label a p x → Labels a ps xs → Labels a (p::ps) (x::xs)

theorem Labels.later {a : Arena} {t : State} {ps xs}
    (ls : Labels a ps xs) (post : Restored a.u t a.kept a.limit) :
    Labels (replace a t) ps xs := by
  induction ls with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨h.member,post.unborrowed _ h.owned,(post.reads _).trans h.loaded,h.normalized,h.fits⟩ ih

theorem Labels.bounded {a : Arena} {ps xs} (ls : Labels a ps xs) :
    ∀ x (_present : x ∈ xs), labelAdmitted x = true := by
  induction ls with
  | nil => simp
  | cons first _ ih => exact List.forall_mem_cons.mpr ⟨first.fits,ih⟩

theorem restored {a : Arena} {t : State} {p : Place} (back : Back a t p)
    (before : Owned a.u.owners p) (after : Owned t.owners p)
    (history : NativeHistory14.Future a.u.owners t.owners) :
    Restored a.u t a.kept a.limit := by
  refine ⟨back.bytes,back.counter,history,back.carries.valid.heap,back.carries.valid.fence,
    fun q => ?_,fun q owned => ?_,fun ptr live => ?_⟩
  · simp [State.read,State.slot,back.bytes,back.regions]
  · by_cases same : q.address = p.address
    · obtain ⟨b,located,_⟩ := before
      obtain ⟨d,prior,_⟩ := owned
      obtain ⟨bf,bp⟩ := NativeLoan14.locate_sound located
      obtain ⟨df,dq⟩ := NativeLoan14.locate_sound prior
      rw [same,bf] at df
      cases Option.some.inj df
      rw [same,bp] at dq
      exact dq ▸ after
    · exact owned.frame (back.frame q.address same)
  · obtain ⟨b,located,empty⟩ := before
    obtain ⟨d,_,found,_,head,_⟩ := live.locate
    have away : ptr.place.address ≠ p.address := by
      intro eq
      rw [eq,(NativeLoan14.locate_sound located).1] at found
      cases Option.some.inj found
      simp [empty] at head
    have still := live.memory (back.frame _ away)
    refine ⟨still,?_⟩
    rw [NativeSharedState14.readShared_eq still,NativeSharedState14.readShared_eq live]
    simp [NativeNormalize14.read,back.regions,back.bytes]

def frame (ptr : Pointer) : MirFrame14.Frame Value :=
  MirFrame14.put (fun _ => none) 12 (some (.receiver ptr))

def one (s : State) (p : Place) : Option (List Nat × State) := do
  let (ptr,m) ← borrow s.owners p.address p .shared
  let out ← NativeUseSlice14.run ⟨s.bytes,m⟩ (frame ptr)
  let t ← releaseLocal out.state ptr
  return (out.endpoints,t)

def endpoints (intervals : List Interval) : List Nat :=
  intervals.flatMap fun i => [i.lo,i.hi+1]

theorem project_words (xs : List WordInterval) :
    words xs = endpoints (xs.map project) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.lo.val :: (x.hi.val+1) :: words xs =
      x.lo.val :: (x.hi.val+1) :: endpoints (xs.map project)
    rw [ih]

theorem one_exact {a : Arena} {p x} (v : a.Valid) (h : Label a p x) :
    ∃ t, one a.u p = some (endpoints x.val,t) ∧ Restored a.u t a.kept a.limit := by
  have norm := h.normalized
  obtain ⟨ptr,m,issued,place,ready,single,_,other⟩ :=
    NativeUseBorrow14.open_exact v.heap v.fence h.member h.owned h.loaded norm
  obtain ⟨out,xs,ran,_,_,_,ends,proj,_,_,_,next,effect⟩ :=
    NativeUseSlice14.run_exact (f := frame ptr) ready rfl rfl
      (fun i mem => (RustNfaRepresentatives.endpoint_fits x h.fits i mem).2.2)
  obtain ⟨t,released,closed⟩ := NativeMemberUse14.close next (NativeMemberUse14.still_single single effect)
  have back := closing v issued effect released other closed.frame closed.heap closed.fence
  have history := (NativeHistory14.borrowed issued).trans (effect.future.trans closed.future)
  refine ⟨t,?_,restored back h.owned (place ▸ closed.owned) history⟩
  simp [one,issued,ran,released,ends,project_words,proj]

def gather : List Place → State → Option (List Nat × State)
  | [],s => some ([],s)
  | p::ps,s => do
    let (front,t) ← one s p
    let (suffix,u) ← gather ps t
    return (front ++ suffix,u)

theorem gathered {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs) :
    ∃ t, gather ps a.u = some (endpoints (xs.map Subtype.val).flatten,t) ∧
      Restored a.u t a.kept a.limit := by
  induction ps generalizing xs a with
  | nil => cases ls; exact ⟨a.u,rfl,Restored.refl v.heap v.fence⟩
  | cons p ps ih =>
    cases ls with
    | cons first rest =>
      obtain ⟨t,ran,post⟩ := one_exact v first
      obtain ⟨u,done,last⟩ := ih (NativeJointRestore14.carries v post).valid (rest.later post)
      refine ⟨u,?_,post.trans last⟩
      change gather ps t = _ at done
      simp [gather,ran,done,endpoints,List.flatMap_append]

def sorted (s : State) (ps : List Place) : Option (List Nat × State) := do
  let (items,t) ← gather ps s
  let pushed := 0xD800 :: 0xE000 :: items
  return (RustNormalization.dedupAdjacent (· == ·)
    (RustNfaRepresentatives.sortBoundaries pushed),t)

theorem sorted_exact {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs) :
    ∃ t, sorted a.u ps = some (RustNfaRepresentatives.sortedBoundaries xs,t) ∧
      Restored a.u t a.kept a.limit := by
  obtain ⟨t,ran,post⟩ := gathered v ls
  refine ⟨t,?_,post⟩
  rw [sorted,ran]
  rfl

end RegexRel.SourceMatch.Trust.NativeUseBoundary14
