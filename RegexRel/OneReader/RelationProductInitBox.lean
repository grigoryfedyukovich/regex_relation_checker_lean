import RegexRel.OneReader.RelationProductInitBase
import RegexRel.OneReader.RelationBoxWord

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem productBoxAlign_read {img k l r svc b} (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    layoutAlignment (proofWorld img (.product k l r) svc) (pointee (.product k l r)) = some b.alignment := by
  have bound : b.alignment < 18446744073709551616 := adm.alignmentBound
  have power : b.alignment &&& (b.alignment-1) = 0 := adm.alignmentPower
  simp [layoutAlignment,proofWorld,world,bsvc,adm.alignmentPositive,bound,power]

theorem productBoxSize_read {img k l r svc b} (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    layoutSize (proofWorld img (.product k l r) svc) (pointee (.product k l r)) = some b.size := by
  have bound : b.size < 18446744073709551616 := adm.sizeBound
  simp [layoutSize,proofWorld,world,bsvc,layoutName,bound]

def productRootNode (k : ProductQuery) (l r : Nfa) (left right : List Nat) : Val :=
  RelationActualNodes.nodeVal (RelationKeys.encode (.product k l r)) ⟨(left,right),none⟩

def productPtrValue (b : BoxReceipt) : Val :=
  .rawPointer b.alignment b.address boxSlot []
def productAlign (k : ProductQuery) (l r : Nfa) (s : Store) (left right : List Nat) (b : BoxReceipt) : Store :=
  let t := (s.set 16 (.node "None" [])).set 13 (productRootNode k l r left right)
  let t := ((t.set 136 (productPtrValue b)).set 137 (.erasedPointer b.address)).set 138 (.nat b.address)
  (((t.set 139 (.nat (b.alignment-1))).set 140 (.nat 0)).set 141 (.bool true))

private theorem product_assign_cons (w : World) (s : Store) (p : Loc) (r : Rhs) (rest : List (Loc × Rhs)) :
    assignAll w s ((p,r)::rest) = ((r.eval w s).bind (store s p)).bind (fun t => assignAll w t rest) := by rfl

def productAlignmentCode : Code :=
  ⟨[(⟨16,[]⟩,Rhs.make "None" []),(⟨13,[]⟩,Rhs.make "SearchNode" [.at ⟨14,[]⟩,.at ⟨16,[]⟩]),
    (⟨136,[]⟩,Rhs.cast (.boxDeref "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>") (.at ⟨12,[.field 0]⟩)),(⟨137,[]⟩,Rhs.cast .erasePointer (.at ⟨136,[]⟩)),
    (⟨138,[]⟩,Rhs.cast .pointerAddress (.at ⟨137,[]⟩)),(⟨139,[]⟩,Rhs.wordOp "Sub" 64 (.alignment "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>") (.nat 1)),
    (⟨140,[]⟩,Rhs.op "BitAnd" [.at ⟨138,[]⟩,.at ⟨139,[]⟩]),(⟨141,[]⟩,Rhs.op "Eq" [.at ⟨140,[]⟩,.nat 0])],.check true (.at ⟨141,[]⟩) 88⟩

theorem productAlignmentCode_exact : productCode[6] = productAlignmentCode := by rfl

private theorem productAlignStep (w : World) (k : ProductQuery) (l r : Nfa) (s : Store)
    (left right : List Nat) (b : BoxReceipt) (adm : BoxAdmissible b)
    (ar : layoutAlignment w "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>" = some b.alignment)
    (box : s 12 = boxValue (.product k l r) b) (back : s boxSlot = backing)
    (clone : s 14 = RelationKeys.product left right) :
    advance w productAlignmentCode s = some (88,productAlign k l r s left right b) := by
  have arb : b.address < 18446744073709551616 := adm.addressBound
  have alb : b.alignment < 18446744073709551616 := adm.alignmentBound
  have ap := adm.alignmentPositive
  have mask : b.address &&& (b.alignment-1) = 0 := adm.addressMask
  change s 503 = backing at back
  have subMask := wordSubOne64 b.alignment adm.alignmentPositive adm.alignmentBound
  have bit : binary "BitAnd" b.address (b.alignment-1) = some (.nat 0) := by simp [binary,mask]
  let ty := "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>"
  let t1 := s.set 16 (.node "None" [])
  let t2 := t1.set 13 (productRootNode k l r left right)
  let t3 := t2.set 136 (productPtrValue b)
  let t4 := t3.set 137 (.erasedPointer b.address)
  let t5 := t4.set 138 (.nat b.address)
  let t6 := t5.set 139 (.nat (b.alignment-1))
  let t7 := t6.set 140 (.nat 0)
  let t8 := t7.set 141 (.bool true)
  have h1 : ((Rhs.make "None" []).eval w s).bind (store s ⟨16,[]⟩) = some t1 := by
    simp [Rhs.eval,store,locate,put,t1]
  have h2 : ((Rhs.make "SearchNode" [.at ⟨14,[]⟩,.at ⟨16,[]⟩]).eval w t1).bind (store t1 ⟨13,[]⟩) = some t2 := by
    simp [Rhs.eval,Arg.eval,load,locate,sub,store,put,t1,t2,clone,productRootNode,RelationActualNodes.nodeVal,RelationKeys.encode,Store.set]
  have h3 : ((Rhs.cast (.boxDeref ty) (.at ⟨12,[.field 0]⟩)).eval w t2).bind (store t2 ⟨136,[]⟩) = some t3 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,walk,sub,store,put,t1,t2,t3,Store.set,box,boxValue,pointee,boxSlot,back,backing,ar,arb,productPtrValue,ty]
  have h4 : ((Rhs.cast .erasePointer (.at ⟨136,[]⟩)).eval w t3).bind (store t3 ⟨137,[]⟩) = some t4 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,sub,store,put,t3,t4,productPtrValue,Store.set]
  have h5 : ((Rhs.cast .pointerAddress (.at ⟨137,[]⟩)).eval w t4).bind (store t4 ⟨138,[]⟩) = some t5 := by
    simp [Rhs.eval,Arg.eval,Cast.eval,load,locate,sub,store,put,t4,t5,arb,Store.set]
  have h6 : ((Rhs.wordOp "Sub" 64 (.alignment ty) (.nat 1)).eval w t5).bind (store t5 ⟨139,[]⟩) = some t6 := by
    simp [Rhs.eval,Arg.eval,ty,ar,subMask,store,locate,put,t6,bind]
  have h7 : ((Rhs.op "BitAnd" [.at ⟨138,[]⟩,.at ⟨139,[]⟩]).eval w t6).bind (store t6 ⟨140,[]⟩) = some t7 := by
    simp [Rhs.eval,Arg.eval,load,locate,sub,store,put,t6,t5,t7,binaryValue,bit,Store.set,bind]
  have h8 : ((Rhs.op "Eq" [.at ⟨140,[]⟩,.nat 0]).eval w t7).bind (store t7 ⟨141,[]⟩) = some t8 := by
    simp [Rhs.eval,Arg.eval,load,locate,sub,store,put,t7,t8,binaryValue,binary,Store.set,bind]
  have h9 : End.next w t8 (.check true (.at ⟨141,[]⟩) 88) = some (88,t8) := by
    simp [End.next,Arg.eval,load,locate,sub,t8,truth,Store.set,bind]
  change (assignAll w s [(⟨16,[]⟩,Rhs.make "None" []),(⟨13,[]⟩,Rhs.make "SearchNode" [.at ⟨14,[]⟩,.at ⟨16,[]⟩]),
    (⟨136,[]⟩,Rhs.cast (.boxDeref ty) (.at ⟨12,[.field 0]⟩)),(⟨137,[]⟩,Rhs.cast .erasePointer (.at ⟨136,[]⟩)),
    (⟨138,[]⟩,Rhs.cast .pointerAddress (.at ⟨137,[]⟩)),(⟨139,[]⟩,Rhs.wordOp "Sub" 64 (.alignment ty) (.nat 1)),
    (⟨140,[]⟩,Rhs.op "BitAnd" [.at ⟨138,[]⟩,.at ⟨139,[]⟩]),(⟨141,[]⟩,Rhs.op "Eq" [.at ⟨140,[]⟩,.nat 0])]).bind
    (End.next w · (.check true (.at ⟨141,[]⟩) 88)) = some (88,t8)
  simp only [product_assign_cons,h1,h2,h3,h4,h5,h6,h7,h8,Option.bind_some]
  exact h9

theorem productInitAlign6 {img k l r svc s left right b} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (box : s 12 = boxValue (.product k l r) b) (back : s boxSlot = backing)
    (clone : s 14 = RelationKeys.product left right) :
    advance (proofWorld img (.product k l r) svc) productCode[6] s = some (88,productAlign k l r s left right b) := by
  rw [productAlignmentCode_exact]
  exact productAlignStep _ k l r s left right b adm (productBoxAlign_read bsvc adm) box back clone

def productNonNull (s : Store) (b : BoxReceipt) : Store :=
  let t := ((s.set 142 (.erasedPointer b.address)).set 143 (.nat b.address)).set 144 (.bool (b.size != 0))
  (((t.set 145 (.bool false)).set 146 (.bool false)).set 147 (.bool true))

theorem productInitNonNull88 {img k l r svc s b} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (ptr : s 136 = productPtrValue b) :
    advance (proofWorld img (.product k l r) svc) productCode[88] s = some (89,productNonNull s b) := by
  have sr := productBoxSize_read (img:=img) (k:=k) (l:=l) (r:=r) bsvc adm
  change layoutSize (proofWorld img (.product k l r) svc) "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>" = some b.size at sr
  have arb : b.address < 18446744073709551616 := adm.addressBound
  have nz : b.address ≠ 0 := Nat.ne_of_gt adm.addressPositive
  have nzb : (b.address == 0) = false := by simp [nz]
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,Cast.eval,wordBinary,truth,binaryValue,binary,compareUnsigned,ptr,productPtrValue,arb,sr,nz,nzb,unaryValue,productNonNull]

def productPlacedBacking (n : Val) : Val := .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" [n]]]
def productBoxDone (s : Store) (n : Val) : Store :=
  (s.set boxSlot .released).set 11 (.node "slice" [n])

theorem productInitFinish89 {img k l r svc s b left right} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (ptr : s 136 = productPtrValue b) (box : s 12 = boxValue (.product k l r) b)
    (back : s boxSlot = backing) (node : s 13 = productRootNode k l r left right) :
    advance (proofWorld img (.product k l r) svc) productCode[89] s = some (7,productBoxDone s (productRootNode k l r left right)) := by
  let t := s.set boxSlot (productPlacedBacking (productRootNode k l r left right))
  have ap := adm.alignmentPositive
  have bp := adm.addressPositive
  have aligned := adm.aligned
  change s 503 = backing at back
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[89].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      ptr,productPtrValue,boxSlot,back,backing,node,ap,bp,aligned,t,productPlacedBacking]
  have called : (proofWorld img (.product k l r) svc).call "std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<analysis::ProductKey>, 1>"
      [boxValue (.product k l r) b] t = some (.node "slice" [productRootNode k l r left right],t.set boxSlot .released) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change finishBox (.product k l r) svc.box t (boxValue (.product k l r) b) = _
    simp [finishBox,bsvc,boxValue,guard,productPtrValue,t,Store.set,productPlacedBacking,sub]
  rw [advance,assigned]
  have refBox : t 12 = boxValue (.product k l r) b := by simp [t,boxSlot,Store.set,box]
  have replace : t.set boxSlot .released = s.set boxSlot .released := by
    funext i
    by_cases h : i = boxSlot <;> simp [t,Store.set,h]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,refBox,called,replace,productBoxDone]

end RegexRel.OneReader.RelationSearch
