module

public import RegexRel.SourceMatch.Trust.NativeUseSearchNext14

/-! Disjoint search writes leave the projected NFA rows readable. The
proof keeps both the transition target word and the registered label
payload. It applies to the deque head update and later node publication. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchFrames14

open NativeDomainOwners14 (State)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeLoan14 (Place)
open NativeNormalize14 (footprint registered)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (GraphsAt Views)
open NativeUseStep14 (GraphAt NfaView readRow stateHeader)
open NativeUseScan14 (RowAt)
open NativeUseAdvance14 (Cursor stride)
open RustNfaArena (Nfa Transition readState)
open RustSearchMachine (Query)

def OwnedByte (s : State) (places : List Place) (p : Nat) : Prop :=
  ∃ owner ∈ places, ∃ r, registered s.owners owner = some r ∧ footprint owner r p

structure Frame (s t : State) (places : List Place) : Prop where
  owners : t.owners = s.owners
  bytes : ∀ p, OwnedByte s places p → t.bytes p = s.bytes p

theorem Frame.heap {s t : State} {places : List Place} (frame : Frame s t places)
    (heap : Valid s.bytes s.owners places) : Valid t.bytes t.owners places := by
  rw [frame.owners]
  exact NativeHeapGuard14.preserve heap heap.registry (fun _ _ => rfl)
    (fun owner member r reg p part => frame.bytes p ⟨owner,member,r,reg,part⟩)

theorem Frame.fence {s t : State} {places : List Place} {limit : Nat}
    (frame : Frame s t places) (fence : Fence s.bytes s.owners places limit)
    (suffix : ∀ p, limit ≤ p → t.bytes p = s.bytes p) : Fence t.bytes t.owners places limit := by
  rw [frame.owners]
  exact ⟨fence.memory,fun p above => (suffix p above).trans (fence.bytes p above),fence.bounds⟩

theorem Frame.read {s t : State} {places : List Place} {owner : Place}
    (frame : Frame s t places) (heap : Valid s.bytes s.owners places) (member : owner ∈ places) :
    t.read owner = s.read owner := by
  obtain ⟨r,rows,reg,decoded⟩ := heap.live owner member
  have next : NativeSet14.read t.bytes r (NativeNormalize14.view owner) = some rows :=
    NativeHeapGuard14.read_frame decoded (fun p contained => frame.bytes p ⟨owner,member,r,reg,contained⟩)
  rw [← NativeUseBorrow14.read_project s owner,← NativeUseBorrow14.read_project t owner]
  simp [NativeNormalize14.read,frame.owners,reg,decoded,next]

theorem transition_frame {s t : State} {places : List Place} {address : Nat} {owner : Place}
    {edge : Transition}
    (held : NativeUseAdvance14.At s places address owner edge)
    (heap : Valid s.bytes s.owners places) (frame : Frame s t places)
    (same : SameBytes s.bytes t.bytes (address+24) 8) :
    NativeUseAdvance14.At t places address owner edge := by
  refine ⟨held.address,held.tracked,by simpa [frame.owners] using held.owner,
    (frame.read heap held.tracked).trans held.bytes,held.normalized,?_⟩
  have target := held.targetWord
  unfold NativeUseAdvance14.target at target ⊢
  rw [same.read_bytes]
  exact target

theorem row_frame {s t : State} {places : List Place} {start index : Nat} {edges : List Transition}
    (row : RowAt s places start index edges)
    (heap : Valid s.bytes s.owners places) (frame : Frame s t places)
    (same : SameBytes s.bytes t.bytes (start+stride*index) (stride*edges.length)) :
    RowAt t places start index edges := by
  induction row with
  | nil i => exact .nil i
  | @cons i e es owner held rest ih =>
    exact .cons (transition_frame held heap frame (same.part (by omega) (by simp [stride]; omega)))
      (ih (same.part (by simp [stride]) (by simp [stride]; omega)))

def rowHeader (view : NfaView) (h : VecHeader14.Header) (id : Nat) : Nat :=
  h.data+view.stateStride*id+view.transitionOffset

def GraphByte (s : State) (view : NfaView) (p : Nat) : Prop :=
  (view.stateHeader ≤ p ∧ p < view.stateHeader+24) ∨
    ∃ h id, stateHeader view s = some h ∧ id < h.len ∧
      ((rowHeader view h id ≤ p ∧ p < rowHeader view h id+24) ∨
        ∃ row, VecHeader14.read s.bytes (rowHeader view h id) = some row ∧
          row.data ≤ p ∧ p < row.data+stride*row.len)

def GraphsByte (s : State) : (query : Query) → Views query → Nat → Prop
  | .single _, view, p => GraphByte s view p
  | .product _ _ _, (a,b), p => GraphByte s a p ∨ GraphByte s b p

theorem row_addresses {s : State} {view : NfaView} {h : VecHeader14.Header}
    {id : Nat} {cursor : Cursor}
    (loaded : stateHeader view s = some h) (selected : readRow view s id = some cursor) :
    id < h.len ∧ ∃ row, VecHeader14.read s.bytes (rowHeader view h id) = some row ∧
      cursor = ⟨row.data,0,row.len⟩ := by
  simp only [readRow,loaded,Bind.bind,Option.bind_some] at selected
  by_cases valid : id < h.len
  · refine ⟨valid,?_⟩
    cases decoded : VecHeader14.read s.bytes (rowHeader view h id) with
    | none =>
      simp only [rowHeader] at decoded
      simp [guard,valid,decoded] at selected
    | some row =>
      simp only [rowHeader] at decoded
      have same : (⟨row.data,0,row.len⟩ : Cursor) = cursor := by
        simpa [guard,valid,decoded] using selected
      exact ⟨row,rfl,same.symm⟩
  · simp [guard,valid] at selected

theorem graph_frame {s t : State} {places : List Place} {view : NfaView} {g : Nfa}
    (graph : GraphAt s places view g) (heap : Valid s.bytes s.owners places) (frame : Frame s t places)
    (same : ∀ p, GraphByte s view p → t.bytes p = s.bytes p) :
    GraphAt t places view g := by
  obtain ⟨h,loaded,length⟩ := graph.header
  have sameHeader : SameBytes s.bytes t.bytes view.stateHeader 24 :=
    fun p lo hi => same p (Or.inl ⟨lo,hi⟩)
  have saved : stateHeader view t = some h := sameHeader.read_header.trans loaded
  refine ⟨⟨h,saved,length⟩,?_⟩
  intro id state selected
  obtain ⟨start,read,edges⟩ := graph.row id state selected
  obtain ⟨inside,row,decoded,cursor⟩ := row_addresses loaded read
  have startEq : start = row.data := congrArg Cursor.base cursor
  have lenEq : state.transitions.length = row.len := congrArg Cursor.remaining cursor
  have keepDescriptor : SameBytes s.bytes t.bytes (rowHeader view h id) 24 :=
    fun p lo hi => same p (Or.inr ⟨h,id,loaded,inside,Or.inl ⟨lo,hi⟩⟩)
  have keepPayload : SameBytes s.bytes t.bytes start (stride*state.transitions.length) := by
    rw [startEq,lenEq]
    exact fun p lo hi => same p (Or.inr ⟨h,id,loaded,inside,Or.inr ⟨row,decoded,lo,hi⟩⟩)
  have nextDescriptor := keepDescriptor.read_header.trans decoded
  simp only [rowHeader] at nextDescriptor
  have nextRead : readRow view t id = some ⟨start,0,state.transitions.length⟩ := by
    simp [readRow,saved,guard,inside,nextDescriptor,cursor]
  exact ⟨start,nextRead,row_frame edges heap frame (by simpa using keepPayload)⟩

theorem graphs_frame {query : Query} {s t : State} {places : List Place} {views : Views query}
    (graphs : GraphsAt s places query views)
    (heap : Valid s.bytes s.owners places) (frame : Frame s t places)
    (same : ∀ p, GraphsByte s query views p → t.bytes p = s.bytes p) :
    GraphsAt t places query views := by
  cases query with
  | single g => exact graph_frame graphs heap frame same
  | product kind left right =>
    obtain ⟨a,b⟩ := views
    obtain ⟨ga,gb⟩ := graphs
    exact ⟨graph_frame ga heap frame (fun p member => same p (Or.inl member)),
      graph_frame gb heap frame (fun p member => same p (Or.inr member))⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchFrames14
