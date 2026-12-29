module

public import RegexRel.SourceMatch.Trust.NativeUseSearchNfaObject14

/-! Two NFA objects can be packed consecutively in one arena. The
    second object preserves the first object's start and accept
    words, both sets of row pointers, and their registered labels. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchNfaPair14

open NativeDomainOwners14 (State)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseEpsilon14 (Rows View)
open NativeUseSearchBootCheck14 (below contained_below)
open NativeUseSearchLayoutCheck14 (Range)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNfaObject14 (covered_epsilon epsilonRegions liveRegions pack rebase)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchReadCheck14 (rowRanges viewRanges)
open NativeUseStep14 (GraphAt stateHeader)
open RustNfaArena (Nfa)
open VecHeader14 (Header)

private theorem same_flatmap {α β : Type} {xs : List α} {f g : α → List β}
    (same : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons,same x (by simp),ih]
    intro i listed
    exact same i (List.mem_cons_of_mem _ listed)

private theorem read_in_range {s t : State} {regions : List Range} {mark base : Nat}
    (bound : below mark regions = true)
    (frame : ∀ p < mark, t.bytes p = s.bytes p)
    (listed : (⟨base,24⟩ : Range) ∈ regions) :
    VecHeader14.read t.bytes base = VecHeader14.read s.bytes base :=
  SameBytes.read_header (fun p lo hi => frame p (contained_below bound ⟨_,listed,lo,hi⟩))

theorem ranges_rebased {s t : State} {v : View} {mark base : Nat} {h : Header}
    (loaded : stateHeader v.graph s = some h)
    (new : stateHeader (rebase v base).graph t = some h)
    (bounds : below mark (liveRegions s v) = true) (frame : ∀ p < mark, t.bytes p = s.bytes p) :
    liveRegions t (rebase v base) = ⟨base,24⟩::(liveRegions s v).tail := by
  have labelRows : (List.range h.len).flatMap (rowRanges t (rebase v base).graph h) =
      (List.range h.len).flatMap (rowRanges s v.graph h) := by
    apply same_flatmap
    intro i listed
    have found : (⟨NativeUseSearchFrames14.rowHeader v.graph h i,24⟩ : Range) ∈ liveRegions s v :=
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨h,by simp [loaded],List.mem_flatMap.mpr ⟨i,listed,by simp [rowRanges]⟩⟩))
    have read := read_in_range bounds frame found
    simp only [rowRanges,NativeUseSearchFrames14.rowHeader,rebase] at read ⊢
    rw [read]
  have epsRows : (List.range h.len).flatMap (fun i =>
      let row := NativeUseEpsilon14.address (rebase v base) h i
      (⟨row,24⟩ : Range)::((VecHeader14.read t.bytes row).toList.map fun e => ⟨e.data,8*e.len⟩)) =
    (List.range h.len).flatMap (fun i =>
      let row := NativeUseEpsilon14.address v h i
      (⟨row,24⟩ : Range)::((VecHeader14.read s.bytes row).toList.map fun e => ⟨e.data,8*e.len⟩)) := by
    apply same_flatmap
    intro i listed
    have found : (⟨NativeUseEpsilon14.address v h i,24⟩ : Range) ∈ liveRegions s v :=
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨h,by simp [loaded],List.mem_flatMap.mpr ⟨i,listed,by simp⟩⟩)
    have read := read_in_range bounds frame found
    simp only [NativeUseEpsilon14.address,rebase] at read ⊢
    rw [read]
  simp only [liveRegions,viewRanges,epsilonRegions,loaded,new,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.cons_append,List.tail_cons]
  rw [labelRows,epsRows]
  rfl

theorem below_rebased {s t : State} {v : View} {mark next base : Nat} {h : Header}
    (loaded : stateHeader v.graph s = some h)
    (new : stateHeader (rebase v base).graph t = some h)
    (bounds : below mark (liveRegions s v) = true) (frame : ∀ p < mark, t.bytes p = s.bytes p)
    (forward : mark ≤ next) (headerRoom : base+24 ≤ next) :
    below next (liveRegions t (rebase v base)) = true := by
  rw [ranges_rebased loaded new bounds frame]
  apply List.all_eq_true.mpr
  intro r member
  rcases List.mem_cons.mp member with rfl | headroom
  · exact decide_eq_true headerRoom
  · exact decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp bounds r
      (List.mem_of_mem_tail headroom)) : r.base+r.width ≤ mark).trans forward)

theorem retained {a b : Arena} {v : View} {g : Nfa}
    (valid : a.Valid) (gAt : GraphAt a.u a.kept v.graph g) (eps : Rows a.u v g)
    (bounds : below a.limit (liveRegions a.u v) = true)
    (kept : b.kept = a.kept) (owners : b.u.owners = a.u.owners) (frame : ∀ p < a.limit, b.u.bytes p = a.u.bytes p) :
    GraphAt b.u b.kept v.graph g ∧ Rows b.u v g ∧ below a.limit (liveRegions b.u v) = true := by
  obtain ⟨h,loaded,length⟩ := gAt.header
  have top : stateHeader v.graph b.u = some h :=
    (read_in_range bounds frame (List.mem_append_left _ (by simp [viewRanges]))).trans loaded
  have ownerFrame : NativeUseSearchFrames14.Frame a.u b.u a.kept := ⟨owners,fun p needed => by
    obtain ⟨o,member,r,registered,used⟩ := needed
    exact frame p (Nat.lt_of_not_ge (fun above => valid.fence.outside o member r registered above used))⟩
  have graph := NativeUseSearchFrames14.graph_frame gAt valid.heap ownerFrame (fun p live => by
    obtain ⟨r,member,inside⟩ := NativeUseSearchReadCheck14.view_covered live
    exact frame p (contained_below bounds ⟨r,List.mem_append_left _ member,inside⟩))
  have identity (v : View) : rebase v v.graph.stateHeader = v := by
    obtain ⟨⟨b,stride,offset⟩,epsilon⟩ := v
    rfl
  have stable := identity v
  have vBounds : below a.limit (liveRegions b.u v) = true := by
    have headerRoom : v.graph.stateHeader+24 ≤ a.limit :=
      of_decide_eq_true (List.all_eq_true.mp bounds ⟨v.graph.stateHeader,24⟩
        (List.mem_append_left _ (by simp [viewRanges])))
    have topRebased : stateHeader (rebase v v.graph.stateHeader).graph b.u = some h := stable.symm ▸ top
    exact stable ▸ below_rebased loaded topRebased bounds frame (Nat.le_refl _) headerRoom
  obtain ⟨u,got,_,rows⟩ := eps.table
  cases Option.some.inj (got.symm.trans loaded)
  refine ⟨kept.symm ▸ graph,⟨h,top,length,?_⟩,vBounds⟩
  intro i row found
  have index : i < h.len := length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  apply NativeUseSearchKey14.subset_frame (rows i row found)
  intro p needed
  obtain ⟨r,member,inside⟩ := covered_epsilon loaded index needed
  exact frame p (contained_below bounds ⟨r,List.mem_append_right _ member,inside⟩)

def packPair (a : Arena) (left right : View) (g h : Nfa) : Option (Arena × View × View) := do
  let (first,v) ← pack a left g.start g.accept
  let (out,w) ← pack first right h.start h.accept
  return (out,v,w)

theorem packed_pair {a : Arena} {left right : View} {g h : Nfa}
    (valid : a.Valid) (leftGraph : GraphAt a.u a.kept left.graph g) (rightGraph : GraphAt a.u a.kept right.graph h)
    (leftEps : Rows a.u left g) (rightEps : Rows a.u right h)
    (leftBounds : below a.limit (liveRegions a.u left) = true)
    (rightBounds : below a.limit (liveRegions a.u right) = true)
    (size : address a+80 ≤ 2^64)
    (ids : g.start < 2^64 ∧ g.accept < 2^64 ∧ h.start < 2^64 ∧ h.accept < 2^64) :
    ∃ out v w, packPair a left right g h = some (out,v,w) ∧ out.Valid ∧
      GraphAt out.u out.kept v.graph g ∧ GraphAt out.u out.kept w.graph h ∧
      NativeUseSearchStart14.SideAt out.u v g ∧ NativeUseSearchStart14.SideAt out.u w h ∧
      WordAt out.u.bytes (NativeUseSearchAccept14.acceptAddress v.graph) g.accept ∧
      WordAt out.u.bytes (NativeUseSearchAccept14.acceptAddress w.graph) h.accept ∧
      out.kept = a.kept ∧ out.u.owners = a.u.owners ∧
      v.graph.stateHeader = address a ∧ w.graph.stateHeader = address a+40 ∧ out.limit = address a+80 ∧
      ∀ p < a.limit, out.u.bytes p = a.u.bytes p := by
  obtain ⟨b,v,first,firstValid,gAt,gStart,gAccept,firstKept,firstOwners,firstLimit,firstHeader,firstView,firstFrame⟩ :=
    NativeUseSearchNfaObject14.packed valid leftGraph leftEps leftBounds (by omega) ids.1 ids.2.1
  obtain ⟨nextGraph,nextEps,nextBounds⟩ :=
    retained valid rightGraph rightEps rightBounds firstKept firstOwners firstFrame
  have leftAligned : (address a+40) % 8 = 0 := by
    unfold address NativeSuffix14.header
    omega
  have secondBase : address b = address a+40 := by
    change 8 * max 1 ((b.limit+7)/8) = address a+40
    rw [firstLimit]
    omega
  have secondRoom : address b+40 ≤ 2^64 := by rw [secondBase]; omega
  have enlarged : a.limit ≤ b.limit := by
    rw [firstLimit]
    exact (NativeSuffix14.nextIndex_above a.limit).trans (Nat.le_add_right _ _)
  have nextBounds' : below b.limit (liveRegions b.u right) = true := by
    exact List.all_eq_true.mpr (fun r member =>
      decide_eq_true ((of_decide_eq_true (List.all_eq_true.mp nextBounds r member) : r.base+r.width ≤ a.limit).trans enlarged))
  obtain ⟨out,w,second,good,hAt,hStart,hAccept,lastKept,lastOwners,lastLimit,_,lastView,lastFrame⟩ :=
    NativeUseSearchNfaObject14.packed firstValid nextGraph nextEps nextBounds' secondRoom ids.2.2.1 ids.2.2.2
  obtain ⟨hdr,loaded,_⟩ := leftGraph.header
  have leftInNext : below b.limit (liveRegions b.u v) = true := by
    rw [firstView] at firstHeader ⊢
    apply below_rebased loaded (firstHeader.trans loaded) leftBounds firstFrame enlarged
    rw [firstLimit]
    omega
  obtain ⟨newGraph,newEps,_⟩ := retained firstValid gAt gStart.epsilon leftInNext lastKept lastOwners lastFrame
  have preservedStart : WordAt out.u.bytes (NativeUseSearchStart14.startAddress v) g.start :=
    SameBytes.word (fun p lo hi => lastFrame p (by
      rw [firstLimit]
      rw [firstView] at hi
      change p < address a+24+8 at hi
      omega)) gStart.start
  have preservedAccept : WordAt out.u.bytes (NativeUseSearchAccept14.acceptAddress v.graph) g.accept :=
    SameBytes.word (fun p lo hi => lastFrame p (by
      rw [firstLimit]
      rw [firstView] at hi
      change p < address a+32+8 at hi
      omega)) gAccept
  refine ⟨out,v,w,?_,good,newGraph,hAt,⟨preservedStart,newEps⟩,hStart,preservedAccept,hAccept,
    lastKept.trans firstKept,lastOwners.trans firstOwners,?_,?_,?_,
    fun p low => (lastFrame p (low.trans_le enlarged)).trans (firstFrame p low)⟩
  · simp [packPair,first,second]
  · exact congrArg (fun view : View => view.graph.stateHeader) firstView
  · exact (congrArg (fun view : View => view.graph.stateHeader) lastView).trans secondBase
  · rw [lastLimit,secondBase]

end RegexRel.SourceMatch.Trust.NativeUseSearchNfaPair14
