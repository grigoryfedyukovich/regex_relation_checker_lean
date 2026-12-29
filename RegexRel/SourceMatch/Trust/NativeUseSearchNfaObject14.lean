module

public import RegexRel.SourceMatch.Trust.NativeUseSearchBootCheck14

/-! Pack the native NFA object consumed by relation search from the
    state vector and the builder's start and accept IDs. The vector
    continues to refer to the same epsilon and labelled rows. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchNfaObject14

open MirIntervalBytes14 (Heap readBytes)
open NativeDomainOwners14 (State)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseEpsilon14 (Rows View)
open NativeUseSearchBootCheck14 (below contained_below)
open NativeUseSearchFrames14 (Frame GraphByte)
open NativeUseSearchKey14 (SubsetByte)
open NativeUseSearchLayoutCheck14 (Covered Range)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchRoot14 (Write writes_frame writes_read)
open NativeUseStep14 (GraphAt NfaView stateHeader)
open RustNfaArena (Nfa readState)
open VecHeader14 (Header)

def rebase (v : View) (base : Nat) : View :=
  ⟨{v.graph with stateHeader := base},v.offset⟩

def epsilonRegions (s : State) (v : View) : List Range :=
  (stateHeader v.graph s).toList.flatMap fun h =>
    (List.range h.len).flatMap fun i =>
      let row := NativeUseEpsilon14.address v h i
      ⟨row,24⟩::((VecHeader14.read s.bytes row).toList.map fun e => ⟨e.data,8*e.len⟩)

theorem covered_epsilon {s : State} {v : View} {h : Header} {i p : Nat}
    (loaded : stateHeader v.graph s = some h) (inside : i < h.len)
    (needed : SubsetByte s (NativeUseEpsilon14.address v h i) p) : Covered (epsilonRegions s v) p := by
  let row := NativeUseEpsilon14.address v h i
  have listed_range (r : Range) (listed : r ∈ ⟨row,24⟩::
      ((VecHeader14.read s.bytes row).toList.map fun e => ⟨e.data,8*e.len⟩)) : r ∈ epsilonRegions s v := by
    exact List.mem_flatMap.mpr ⟨h,by simp [loaded],List.mem_flatMap.mpr ⟨i,List.mem_range.mpr inside,listed⟩⟩
  rcases needed with ⟨lo,hi⟩ | ⟨e,found,lo,hi⟩
  · exact ⟨⟨row,24⟩,listed_range _ (by simp),lo,hi⟩
  · exact ⟨⟨e.data,8*e.len⟩,listed_range _ (by simp [row,found]),lo,hi⟩

def liveRegions (s : State) (v : View) : List Range :=
  NativeUseSearchReadCheck14.viewRanges s v.graph ++ epsilonRegions s v

def writes (base : Nat) (h : Header) (start accept : Nat) : List Write :=
  [⟨base,VecHeader14.encode h⟩,Write.word (base+24) start,Write.word (base+32) accept]

def install (a : Arena) (base : Nat) (h : Header) (start accept : Nat) : Arena :=
  NativeJointGraphHeap14.alter a ((writes base h start accept).foldl Write.run a.u.bytes) (base+40)

def pack (a : Arena) (v : View) (start accept : Nat) : Option (Arena × View) := do
  let h ← stateHeader v.graph a.u
  let base := address a
  guard (base+40 ≤ 2^64 ∧ start < 2^64 ∧ accept < 2^64)
  return (install a base h start accept,rebase v base)

private theorem word_length (n : Nat) : (VecHeader14.encodeWord n).length = 8 := rfl

theorem write_ranges {base start accept : Nat} {h : Header} :
    (writes base h start accept).Pairwise Write.Apart := by
  simp [writes,Write.word,Write.Apart,NativeNormalize14.disjoint,VecHeader14.encode_size,word_length]

theorem bytes_frame {a : Arena} {base start accept p : Nat} {h : Header}
    (outside : p < base ∨ base+40 ≤ p) :
    (install a base h start accept).u.bytes p = a.u.bytes p := by
  apply writes_frame
  intro w found
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl <;>
    simp only [Write.Outside,Write.word,VecHeader14.encode_size,word_length] <;> omega

theorem installed_fields {a : Arena} {base start accept : Nat} {h : Header}
    (positive : 0 < base) (aligned : base % 8 = 0) (fits : base+40 ≤ 2^64)
    (hLegal : h.legal) (startFits : start < 2^64) (acceptFits : accept < 2^64) :
    VecHeader14.read (install a base h start accept).u.bytes base = some h ∧
      WordAt (install a base h start accept).u.bytes (base+24) start ∧
      WordAt (install a base h start accept).u.bytes (base+32) accept := by
  have headRead : readBytes (install a base h start accept).u.bytes base 24 = some (VecHeader14.encode h) := by
    simpa only [install,NativeJointGraphHeap14.alter,VecHeader14.encode_size] using
      (writes_read (mem := a.u.bytes) write_ranges (w := ⟨base,VecHeader14.encode h⟩) (by simp [writes]))
  have head : VecHeader14.read (install a base h start accept).u.bytes base = some h := by
    unfold VecHeader14.read
    rw [ite_eq_left ⟨positive,aligned,show base+24 ≤ 2^64 by omega⟩,headRead,Option.bind_some,
      VecHeader14.header_roundtrip _ hLegal]
  refine ⟨head,⟨?_,startFits⟩,⟨?_,acceptFits⟩⟩
  · exact writes_read (mem := a.u.bytes) write_ranges (w := .word (base+24) start) (by simp [writes])
  · exact writes_read (mem := a.u.bytes) write_ranges (w := .word (base+32) accept) (by simp [writes])

theorem moved_graph {s : State} {kept : List NativeLoan14.Place} {v : View} {g : Nfa} {h : Header} {base : Nat}
    (graph : GraphAt s kept v.graph g) (loaded : stateHeader v.graph s = some h)
    (next : VecHeader14.read s.bytes base = some h) : GraphAt s kept (rebase v base).graph g := by
  obtain ⟨old,prior,size⟩ := graph.header
  cases Option.some.inj (prior.symm.trans loaded)
  refine ⟨⟨h,next,size⟩,?_⟩
  intro i row found
  obtain ⟨data,decoded,held⟩ := graph.row i row found
  refine ⟨data,?_,held⟩
  simp only [NativeUseStep14.readRow,loaded] at decoded
  simp only [NativeUseStep14.readRow,stateHeader,rebase,next]
  exact decoded

theorem packed {a : Arena} {v : View} {g : Nfa}
    (valid : a.Valid) (graph : GraphAt a.u a.kept v.graph g) (epsilon : Rows a.u v g)
    (live : below a.limit (liveRegions a.u v) = true)
    (size : address a+40 ≤ 2^64) (start : g.start < 2^64) (accept : g.accept < 2^64) :
    ∃ out moved, pack a v g.start g.accept = some (out,moved) ∧ out.Valid ∧
      GraphAt out.u out.kept moved.graph g ∧ NativeUseSearchStart14.SideAt out.u moved g ∧
      WordAt out.u.bytes (NativeUseSearchAccept14.acceptAddress moved.graph) g.accept ∧
      out.kept = a.kept ∧ out.u.owners = a.u.owners ∧ out.limit = address a+40 ∧
      stateHeader moved.graph out.u = stateHeader v.graph a.u ∧ moved = rebase v (address a) ∧
      ∀ p, p < a.limit → out.u.bytes p = a.u.bytes p := by
  obtain ⟨h,loaded,length⟩ := graph.header
  let base := address a
  let out := install a base h g.start g.accept
  let moved := rebase v base
  have ran : pack a v g.start g.accept = some (out,moved) := by
    have fits : address a+40 ≤ 2^64 ∧ g.start < 2^64 ∧ g.accept < 2^64 := ⟨size,start,accept⟩
    simp only [pack,loaded,Option.bind_eq_bind,Option.bind_some,guard,fits,true_and,ite_true,out,moved,base,pure]
  have high : a.limit ≤ base := NativeSuffix14.nextIndex_above a.limit
  have frame (p : Nat) (low : p < a.limit) : out.u.bytes p = a.u.bytes p :=
    bytes_frame (Or.inl (low.trans_le high))
  have ownerFrame : Frame a.u out.u a.kept := ⟨rfl,fun p live => by
    obtain ⟨o,member,r,registered,used⟩ := live
    exact frame p (Nat.lt_of_not_ge (fun above => valid.fence.outside o member r registered above used))⟩
  have good : out.Valid := (NativeJointGraphHeap14.refresh valid (show a.limit ≤ base+40 by omega)
    (fun p high => bytes_frame (Or.inr high)) (fun o member r reg p used =>
      ownerFrame.bytes p ⟨o,member,r,reg,used⟩)).1
  have old : GraphAt out.u out.kept v.graph g :=
    NativeUseSearchFrames14.graph_frame graph valid.heap ownerFrame (fun p needed => by
      obtain ⟨r,member,contains⟩ := NativeUseSearchReadCheck14.view_covered needed
      exact frame p (contained_below live ⟨r,List.mem_append_left _ member,contains⟩))
  have positive : 0 < base := Nat.mul_pos (by decide) (NativeSuffix14.nextIndex_positive a.limit)
  have aligned : base % 8 = 0 := Nat.mul_mod_right _ _
  obtain ⟨newHeader,startWord,acceptWord⟩ := installed_fields positive aligned size
    (VecHeader14.read_valid _ _ _ loaded).2.2.2 start accept
  have oldHeader : stateHeader v.graph out.u = some h :=
    (SameBytes.read_header (fun p lo hi => frame p (contained_below live
      ⟨⟨v.graph.stateHeader,24⟩,List.mem_append_left _ (by simp [NativeUseSearchReadCheck14.viewRanges]),lo,hi⟩))).trans loaded
  obtain ⟨vHeader,vLoaded,_,rows⟩ := epsilon.table
  cases Option.some.inj (vLoaded.symm.trans loaded)
  have rowsMoved : Rows out.u moved g := by
    refine ⟨h,newHeader,length,?_⟩
    intro i row found
    have index : i < h.len := length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
    apply NativeUseSearchKey14.subset_frame (rows i row found)
    intro p needed
    obtain ⟨r,member,contains⟩ := covered_epsilon loaded index needed
    exact frame p (contained_below live ⟨r,List.mem_append_right _ member,contains⟩)
  exact ⟨out,moved,ran,good,moved_graph old oldHeader newHeader,⟨startWord,rowsMoved⟩,acceptWord,rfl,rfl,rfl,
    newHeader.trans loaded.symm,rfl,frame⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchNfaObject14
