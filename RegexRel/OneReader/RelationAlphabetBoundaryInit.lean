import RegexRel.OneReader.RelationAlphabetBoundarySteps
import Init.Data.Nat.Bitwise.Lemmas

/-! Checked allocation transfer and six-block entry to the alphabet loop.
The Box local is no longer an owner after transfer to the Vec; no physical
free of the transferred allocation is asserted by this value-level model. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture MatchSizeBuilderCalls RustIntervals
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

structure AddressOK (address : Nat) : Prop where
  nonnull : address ≠ 0
  width : address < 2^64
  aligned : address % 4 = 0

theorem address4 : AddressOK 4 := ⟨by decide,by decide,by decide⟩

def allocated (address : Nat) (labels : List (List Interval)) : Store :=
  ((entry labels).set allocation backing).set 3 (boxValue address)
def alignedState (address : Nat) (s : Store) : Store :=
  ((((((s.set 31 (.rawPointer 4 address allocation [])).set 32 (.erasedPointer address)).set 33 (.nat address)).set 34
    (.nat 3)).set 35 (.nat 0)).set 36 (.bool true))
def nonnullState (address : Nat) (s : Store) : Store :=
  ((((((s.set 37 (.erasedPointer address)).set 38 (.nat address)).set 39 (.bool true)).set 40
    (.bool false)).set 41 (.bool false)).set 42 (.bool true))
def initialized : Val := .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" [.nat 55296,.nat 57344]]]
def transferred (s : Store) : Store :=
  ((s.set allocation initialized).set allocation .released).set 2 (natVector [55296,57344])
def firstIter (s : Store) : Store := s.set 4 (iter (.ref root []) 0)
def enteredLoop (s : Store) : Store := (firstIter s).set 5 (iter (.ref root []) 0)

private theorem mask_eq (address : Nat) (aligned : address % 4 = 0) : address &&& 3 = 0 := by
  simpa [show (2^2-1 : Nat) = 3 by decide] using (Nat.and_two_pow_sub_one_eq_mod address 2).trans aligned

local macro "step_simp" : tactic => `(tactic|
  simp [advance,boundariesCode,world,assignAll,Rhs.eval,Arg.eval,Cast.eval,load,store,locate,walk,sub,put,End.next,
    truth,ss,so,readPlain,receiver,intoSliceIter,iter,unit,root,allocation,labelVector,entry,blank,boxValue,backing,boxType,
    natVector,guard,pure,bind,wordBinary,binary,unaryValue,binaryValue,compareUnsigned,layoutAlignment,layoutSize,layoutName,
    initialized,allocated,alignedState,nonnullState,transferred,firstIter,enteredLoop, *])

private theorem alloc_step (img : Array String) (address : Nat) (labels : List (List Interval)) :
    advance (world img address) boundariesCode[0] (entry labels) = some (1,allocated address labels) := by
  step_simp

private theorem assign_cons (w : World) (s : Store) (p : Loc) (r : Rhs) (rest : List (Loc × Rhs)) :
    assignAll w s ((p,r)::rest) = ((r.eval w s).bind (store s p)).bind (fun t => assignAll w t rest) := by rfl

-- The layout and fixed-width subtraction are closed constants. Keeping their
-- evaluations separate prevents gigantic simp traces through the word model.
private theorem box_align (img : Array String) (address : Nat) :
    layoutAlignment (world img address) boxType = some 4 := by rfl
private theorem minus_one : wordBinary "Sub" 64 4 1 = some (.nat 3) := by rfl

private theorem align_step (img : Array String) (address : Nat) (ok : AddressOK address) (s : Store)
    (box : s 3 = boxValue address) (mem : s allocation = backing) :
    advance (world img address) boundariesCode[1] s = some (20,alignedState address s) := by
  have width : address < 18446744073709551616 := ok.width
  have mask : address &&& 3 = 0 := mask_eq address ok.aligned
  let w := world img address
  let t1 := s.set 31 (.rawPointer 4 address allocation [])
  let t2 := t1.set 32 (.erasedPointer address)
  let t3 := t2.set 33 (.nat address)
  let t4 := t3.set 34 (.nat 3)
  let t5 := t4.set 35 (.nat 0)
  let t6 := t5.set 36 (.bool true)
  have h1 : ((Rhs.cast (.boxDeref boxType) (.at ⟨3,[.field 0]⟩)).eval w s).bind (store s ⟨31,[]⟩) = some t1 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,walk,sub,box,boxValue,mem,backing,width,box_align,w,store,put,t1]
  have h2 : ((Rhs.cast .erasePointer (.at ⟨31,[]⟩)).eval w t1).bind (store t1 ⟨32,[]⟩) = some t2 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,sub,store,put,t1,t2]
  have h3 : ((Rhs.cast .pointerAddress (.at ⟨32,[]⟩)).eval w t2).bind (store t2 ⟨33,[]⟩) = some t3 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,sub,store,put,t2,t3,width]
  have h4 : ((Rhs.wordOp "Sub" 64 (.alignment boxType) (.nat 1)).eval w t3).bind (store t3 ⟨34,[]⟩) = some t4 := by
    simp [Rhs.eval,Arg.eval,box_align,w,minus_one,store,locate,put,t4,bind]
  have h5 : ((Rhs.op "BitAnd" [.at ⟨33,[]⟩,.at ⟨34,[]⟩]).eval w t4).bind (store t4 ⟨35,[]⟩) = some t5 := by
    simp [Rhs.eval,Arg.eval,load,locate,sub,store,put,t4,t3,t5,binaryValue,binary,mask,bind]
  have h6 : ((Rhs.op "Eq" [.at ⟨35,[]⟩,.nat 0]).eval w t5).bind (store t5 ⟨36,[]⟩) = some t6 := by
    simp [Rhs.eval,Arg.eval,load,locate,sub,store,put,t5,t6,binaryValue,binary,bind]
  have h7 : End.next w t6 (.check true (.at ⟨36,[]⟩) 20) = some (20,t6) := by
    simp [End.next,Arg.eval,load,locate,sub,t6,truth,bind]
  change (assignAll w s boundariesCode[1].body).bind (boundariesCode[1].last.next w) = some (20,t6)
  change (assignAll w s [(⟨31,[]⟩,Rhs.cast (.boxDeref boxType) (.at ⟨3,[.field 0]⟩)),(⟨32,[]⟩,Rhs.cast .erasePointer (.at ⟨31,[]⟩)),
    (⟨33,[]⟩,Rhs.cast .pointerAddress (.at ⟨32,[]⟩)),(⟨34,[]⟩,Rhs.wordOp "Sub" 64 (.alignment boxType) (.nat 1)),
    (⟨35,[]⟩,Rhs.op "BitAnd" [.at ⟨33,[]⟩,.at ⟨34,[]⟩]),(⟨36,[]⟩,Rhs.op "Eq" [.at ⟨35,[]⟩,.nat 0])]).bind
    (End.next w · (.check true (.at ⟨36,[]⟩) 20)) = some (20,t6)
  simp only [assign_cons,h1,h2,h3,h4,h5,h6,Option.bind_some]
  exact h7

private theorem null_step (img : Array String) (address : Nat) (ok : AddressOK address) (s : Store)
    (ptr : s 31 = .rawPointer 4 address allocation []) :
    advance (world img address) boundariesCode[20] s = some (21,nonnullState address s) := by
  have width : address < 18446744073709551616 := ok.width
  have nz := ok.nonnull
  have beq : (address == 0) = false := by simp [nz]
  step_simp

private theorem transfer_step (img : Array String) (address : Nat) (ok : AddressOK address) (s : Store)
    (ptr : s 31 = .rawPointer 4 address allocation []) (box : s 3 = boxValue address) (mem : s allocation = backing) :
    advance (world img address) boundariesCode[21] s = some (2,transferred s) := by
  have nz := ok.nonnull
  have pos : 0 < address := Nat.pos_of_ne_zero nz
  have align := ok.aligned
  change s 43 = backing at mem
  step_simp

private theorem iter_step (img : Array String) (address : Nat) (labels : List (List Interval)) (s : Store)
    (one : s 1 = .ref root []) (owner : s root = labelVector labels) :
    advance (world img address) boundariesCode[2] s = some (3,firstIter s) := by
  change s 100 = labelVector labels at owner
  step_simp

private theorem loop_step (img : Array String) (address : Nat) (s : Store) :
    advance (world img address) boundariesCode[3] (firstIter s) = some (4,enteredLoop s) := by
  step_simp

theorem start_loop {img : Array String} (address : Nat) (ok : AddressOK address) (labels : List (List Interval)) :
    ∃ t, follow (world img address) boundariesCode [0,1,20,21,2,3,4] (entry labels) = some t ∧
      OuterFrame labels 0 [55296,57344] t := by
  let a := allocated address labels
  let b := alignedState address a
  let c := nonnullState address b
  let d := transferred c
  refine ⟨enteredLoop d,?_,?_⟩
  · rw [follow_step (by rfl) (alloc_step img address labels)]
    rw [follow_step (by rfl) (align_step img address ok a (by simp [a,allocated,allocation]) (by simp [a,allocated,allocation]))]
    rw [follow_step (by rfl) (null_step img address ok b (by simp [b,alignedState]))]
    rw [follow_step (by rfl) (transfer_step img address ok c (by simp [c,b,nonnullState,alignedState])
      (by simp [c,b,a,nonnullState,alignedState,allocated]) (by simp [c,b,a,nonnullState,alignedState,allocated,allocation]))]
    rw [follow_step (by rfl) (iter_step img address labels d
      (by simp [d,c,b,a,transferred,nonnullState,alignedState,allocated,entry,root,allocation])
      (by simp [d,c,b,a,transferred,nonnullState,alignedState,allocated,entry,root,allocation]))]
    rw [follow_step (by rfl) (loop_step img address d),follow_last]
  · constructor <;> simp [d,c,b,a,enteredLoop,firstIter,transferred,nonnullState,alignedState,allocated,entry,root,allocation,ss,so]

end RegexRel.OneReader.RelationAlphabet
