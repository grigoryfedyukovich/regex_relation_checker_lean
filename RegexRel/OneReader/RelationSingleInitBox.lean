import RegexRel.OneReader.RelationSingleInitBase
import RegexRel.OneReader.RelationBoxWord

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem boxAlign_read {img g svc b} (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    layoutAlignment (proofWorld img (.single g) svc) (pointee (.single g)) = some b.alignment := by
  have bound : b.alignment < 18446744073709551616 := adm.alignmentBound
  have power : b.alignment &&& (b.alignment-1) = 0 := adm.alignmentPower
  simp [layoutAlignment,proofWorld,world,bsvc,adm.alignmentPositive,bound,power]

theorem boxSize_read {img g svc b} (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    layoutSize (proofWorld img (.single g) svc) (pointee (.single g)) = some b.size := by
  have bound : b.size < 18446744073709551616 := adm.sizeBound
  simp [layoutSize,proofWorld,world,bsvc,layoutName,bound]

def rootNode (g : Nfa) (key : List Nat) : Val :=
  RelationActualNodes.nodeVal (RelationKeys.encode (.single g)) ⟨key,none⟩

def ptrValue (g : Nfa) (b : BoxReceipt) : Val :=
  .rawPointer b.alignment b.address boxSlot []
def singleAlign (g : Nfa) (s : Store) (key : List Nat) (b : BoxReceipt) : Store :=
  let t := (s.set 13 (.node "None" [])).set 10 (rootNode g key)
  let t := ((t.set 115 (ptrValue g b)).set 116 (.erasedPointer b.address)).set 117 (.nat b.address)
  (((t.set 118 (.nat (b.alignment-1))).set 119 (.nat 0)).set 120 (.bool true))

private theorem assign_cons_single (w : World) (s : Store) (p : Loc) (r : Rhs) (rest : List (Loc × Rhs)) :
  assignAll w s ((p,r)::rest) = ((r.eval w s).bind (store s p)).bind (fun t => assignAll w t rest) := rfl

def singleAlignmentCode : Code := { body := [({ base := 13, path := [] }, Rhs.make "None" []), ({ base := 10, path := [] }, Rhs.make "SearchNode" [Arg.at { base := 11, path := [] }, Arg.at { base := 13, path := [] }]), ({ base := 115, path := [] }, Rhs.cast (Cast.boxDeref "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (Arg.at { base := 9, path := [Step.field 0] })), ({ base := 116, path := [] }, Rhs.cast (Cast.erasePointer) (Arg.at { base := 115, path := [] })), ({ base := 117, path := [] }, Rhs.cast (Cast.pointerAddress) (Arg.at { base := 116, path := [] })), ({ base := 118, path := [] }, Rhs.wordOp "Sub" 64 (Arg.alignment "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (Arg.nat 1)), ({ base := 119, path := [] }, Rhs.op "BitAnd" [Arg.at { base := 117, path := [] }, Arg.at { base := 118, path := [] }]), ({ base := 120, path := [] }, Rhs.op "Eq" [Arg.at { base := 119, path := [] }, Arg.nat 0])], last := End.check true (Arg.at { base := 120, path := [] }) 76 }

theorem single_alignment_code : singleCode[5] = singleAlignmentCode := rfl

theorem singleAlignStep (w : World) {g s key b} (adm : BoxAdmissible b)
    (ar : layoutAlignment w "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>" = some b.alignment)
    (box : s 9 = boxValue (.single g) b) (back : s boxSlot = backing)
    (clone : s 11 = RelationKeys.subset key) :
    advance w singleAlignmentCode s = some (76,singleAlign g s key b) := by
  have arb : b.address < 18446744073709551616 := adm.addressBound
  have alb : b.alignment < 18446744073709551616 := adm.alignmentBound
  have ap := adm.alignmentPositive
  have mask : b.address &&& (b.alignment-1) = 0 := adm.addressMask
  change s 503 = backing at back
  have subMask := wordSubOne64 b.alignment adm.alignmentPositive adm.alignmentBound
  have bit : binary "BitAnd" b.address (b.alignment-1) = some (.nat 0) := by simp [binary,mask]
  let t1 := s.set 13 (.node "None" [])
  let t2 := t1.set 10 (rootNode g key)
  let t3 := t2.set 115 (ptrValue g b)
  let t4 := t3.set 116 (.erasedPointer b.address)
  let t5 := t4.set 117 (.nat b.address)
  let t6 := t5.set 118 (.nat (b.alignment-1))
  let t7 := t6.set 119 (.nat 0)
  let t8 := t7.set 120 (.bool true)
  have h1 : ((Rhs.make "None" []).eval w s).bind (store s ⟨13,[]⟩) = some t1 := by rfl
  have h2 : ((Rhs.make "SearchNode" [.at ⟨11,[]⟩,.at ⟨13,[]⟩]).eval w t1).bind (store t1 ⟨10,[]⟩) = some t2 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,t1,t2,clone,rootNode,RelationActualNodes.nodeVal,RelationKeys.encode]
  have h3 : ((Rhs.cast (.boxDeref "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (.at ⟨9,[.field 0]⟩)).eval w t2).bind (store t2 ⟨115,[]⟩) = some t3 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,Cast.eval,t3,t2,t1,box,boxValue,pointee,boxSlot,back,backing,ar,arb,ptrValue]
  have h4 : ((Rhs.cast .erasePointer (.at ⟨115,[]⟩)).eval w t3).bind (store t3 ⟨116,[]⟩) = some t4 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,Cast.eval,t4,t3,ptrValue]
  have h5 : ((Rhs.cast .pointerAddress (.at ⟨116,[]⟩)).eval w t4).bind (store t4 ⟨117,[]⟩) = some t5 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,Cast.eval,t5,t4,arb]
  have h6 : ((Rhs.wordOp "Sub" 64 (.alignment "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (.nat 1)).eval w t5).bind (store t5 ⟨118,[]⟩) = some t6 := by
    simp [Rhs.eval,Arg.eval,ar,subMask,store,locate,put,t6]
  have h7 : ((Rhs.op "BitAnd" [.at ⟨117,[]⟩,.at ⟨118,[]⟩]).eval w t6).bind (store t6 ⟨119,[]⟩) = some t7 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,binaryValue,bit,t7,t6,t5]
  have h8 : ((Rhs.op "Eq" [.at ⟨119,[]⟩,.nat 0]).eval w t7).bind (store t7 ⟨120,[]⟩) = some t8 := by
    simp [Rhs.eval,Arg.eval,load,locate,walk,sub,store,put,Store.set,binaryValue,binary,t8,t7]
  have done : End.next w t8 (.check true (.at ⟨120,[]⟩) 76) = some (76,t8) := by
    simp [End.next,Arg.eval,load,locate,walk,sub,truth,Store.set,t8]
  simp only [advance,singleAlignmentCode]
  change (assignAll w s [({ base := 13, path := [] }, Rhs.make "None" []), ({ base := 10, path := [] }, Rhs.make "SearchNode" [Arg.at { base := 11, path := [] }, Arg.at { base := 13, path := [] }]), ({ base := 115, path := [] }, Rhs.cast (Cast.boxDeref "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (Arg.at { base := 9, path := [Step.field 0] })), ({ base := 116, path := [] }, Rhs.cast (Cast.erasePointer) (Arg.at { base := 115, path := [] })), ({ base := 117, path := [] }, Rhs.cast (Cast.pointerAddress) (Arg.at { base := 116, path := [] })), ({ base := 118, path := [] }, Rhs.wordOp "Sub" 64 (Arg.alignment "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>") (Arg.nat 1)), ({ base := 119, path := [] }, Rhs.op "BitAnd" [Arg.at { base := 117, path := [] }, Arg.at { base := 118, path := [] }]), ({ base := 120, path := [] }, Rhs.op "Eq" [Arg.at { base := 119, path := [] }, Arg.nat 0])]).bind ((End.check true (Arg.at { base := 120, path := [] }) 76).next w) = _
  change (assignAll w s _).bind ((End.check true (.at ⟨120,[]⟩) 76).next w) = _
  simp only [assign_cons_single,h1,h2,h3,h4,h5,h6,h7,h8,Option.bind_some]
  exact done

theorem initAlign5 {img g svc s key b} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (box : s 9 = boxValue (.single g) b) (back : s boxSlot = backing)
    (clone : s 11 = RelationKeys.subset key) :
    advance (proofWorld img (.single g) svc) singleCode[5] s = some (76,singleAlign g s key b) := by
  rw [single_alignment_code]
  exact singleAlignStep _ adm (boxAlign_read bsvc adm) box back clone

def singleNonNull (s : Store) (b : BoxReceipt) : Store :=
  let t := ((s.set 121 (.erasedPointer b.address)).set 122 (.nat b.address)).set 123 (.bool (b.size != 0))
  (((t.set 124 (.bool false)).set 125 (.bool false)).set 126 (.bool true))

theorem initNonNull76 {img g svc s b} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (ptr : s 115 = ptrValue g b) :
    advance (proofWorld img (.single g) svc) singleCode[76] s = some (77,singleNonNull s b) := by
  have sr := boxSize_read (img:=img) (g:=g) bsvc adm
  change layoutSize (proofWorld img (.single g) svc) "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>" = some b.size at sr
  have arb : b.address < 18446744073709551616 := adm.addressBound
  have nz : b.address ≠ 0 := Nat.ne_of_gt adm.addressPositive
  have nzb : (b.address == 0) = false := by simp [nz]
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,Cast.eval,wordBinary,truth,binaryValue,binary,compareUnsigned,ptr,ptrValue,arb,sr,nz,nzb,unaryValue,singleNonNull]

def placedBacking (n : Val) : Val := .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" [n]]]
def singleBoxDone (s : Store) (n : Val) : Store :=
  (s.set boxSlot .released).set 8 (.node "slice" [n])

theorem initFinish77 {img g svc s b key} (bsvc : svc.box = some b) (adm : BoxAdmissible b)
    (ptr : s 115 = ptrValue g b) (box : s 9 = boxValue (.single g) b)
    (back : s boxSlot = backing) (node : s 10 = rootNode g key) :
    advance (proofWorld img (.single g) svc) singleCode[77] s = some (6,singleBoxDone s (rootNode g key)) := by
  let t := s.set boxSlot (placedBacking (rootNode g key))
  have ap := adm.alignmentPositive
  have bp := adm.addressPositive
  have aligned := adm.aligned
  change s 503 = backing at back
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[77].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      ptr,ptrValue,boxSlot,back,backing,node,ap,bp,aligned,t,placedBacking]
  have called : (proofWorld img (.single g) svc).call "std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<SubsetKey>, 1>"
      [boxValue (.single g) b] t = some (.node "slice" [rootNode g key],t.set boxSlot .released) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change finishBox (.single g) svc.box t (boxValue (.single g) b) = _
    simp [finishBox,bsvc,boxValue,guard,ptrValue,t,Store.set,placedBacking,sub]
  rw [advance,assigned]
  have r : t 9 = boxValue (.single g) b := by simp [t,boxSlot,Store.set,box]
  have replace : t.set boxSlot .released = s.set boxSlot .released := by
    funext i
    by_cases h : i = boxSlot <;> simp [t,Store.set,h]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,replace,singleBoxDone]

end RegexRel.OneReader.RelationSearch
