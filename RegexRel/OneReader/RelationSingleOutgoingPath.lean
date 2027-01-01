import RegexRel.OneReader.RelationSingleOutgoing
import RegexRel.OneReader.RelationSingleAttemptPreserve

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchStorage (Node nodeAt)
open RustAstAdapter (CheckedSet)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
open RelationAlphabet (checkedServices AddressOK representativeGate)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def preparedReps (s : Store) (id : Nat) (labels : List CheckedSet) : Store :=
  let t := ((outgoingKey (outgoingIndex s id) id).set 59 (planValue id)).set 58
    (.node "slice" (labels.map RelationOutgoing.encodeLabel))
  let t := (outgoingRef t).set 64 (representativeValues labels)
  (t.set 67 (representativeValues labels)).set 68 (representativeValues labels)

theorem outgoing_path {img g svc s st id address} (outerGate : RelationOutgoing.outer.check img = true)
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (repGate : representativeGate img = true) (ok : AddressOK address)
    (resources : Resources) (wf : NfaWF resources g)
    (h : s 8 = actualNodes (.single g) st) (i : s 23 = .nat id)
    (r : s 1 = .ref 505 []) (v : s 505 = BuilderEntry.encodeNfa g)
    (n : Node (.single g)) (found : nodeAt st id = some n)
    (labels : List CheckedSet) (out : RustNfaOutgoing.outgoing g n.key = some labels) :
    Reaches (proofWorld img (.single g) (checkedServices img address svc)) singleCode
      [31,32,33,34,35,36,37,38,39] s (fun t => t = preparedReps s id labels) := by
  let sv := checkedServices img address svc
  let t32 := outgoingIndex s id
  let t33 := outgoingKey t32 id
  let t34 := t33.set 59 (planValue id)
  let t35 := t34.set 58 (.node "slice" (labels.map RelationOutgoing.encodeLabel))
  let t36 := outgoingRef t35
  let t37 := t36.set 64 (representativeValues labels)
  let t38 := t37.set 67 (representativeValues labels)
  have r32 : t32 62 = .ref 8 [id] := by simp [t32,outgoingIndex,Store.set]
  have n33 : t33 8 = actualNodes (.single g) st := by simp [t33,t32,outgoingKey,outgoingIndex,Store.set,h]
  have k33 : t33 60 = .ref 8 [id,0,0] := by simp [t33,outgoingKey,Store.set]
  have r33 : t33 1 = .ref 505 [] := by simp [t33,t32,outgoingKey,outgoingIndex,Store.set,r]
  have v33 : t33 505 = BuilderEntry.encodeNfa g := by simp [t33,t32,outgoingKey,outgoingIndex,Store.set,v]
  have n34 : t34 8 = actualNodes (.single g) st := by simp [t34,Store.set,n33]
  have v34 : t34 505 = BuilderEntry.encodeNfa g := by simp [t34,Store.set,v33]
  have p34 : t34 59 = planValue id := by simp [t34,Store.set]
  have r36 : t36 65 = .ref 58 [] := by simp [t36,outgoingRef,Store.set]
  have v36 : t36 58 = .node "slice" (labels.map RelationOutgoing.encodeLabel) := by simp [t36,t35,outgoingRef,Store.set]
  have r37 : t37 64 = representativeValues labels := by simp [t37,Store.set]
  have r38 : t38 67 = representativeValues labels := by simp [t38,Store.set]
  apply Reaches.step rfl (outgoingIndex31 (svc:=sv) h i n found)
  apply Reaches.step rfl (outgoingKey32 r32)
  apply Reaches.step rfl (outgoing33 outerGate n33 k33 r33 v33 n found)
  apply Reaches.step rfl (outgoing34 innerGate leaf n34 v34 p34 n found labels out)
  apply Reaches.step rfl (outgoing35 (s:=t35))
  apply Reaches.step rfl (outgoing36 repGate ok resources wf n.key labels out r36 v36)
  apply Reaches.step rfl (outgoing37 (show t37 64 = .node "Chars" _ from r37))
  apply Reaches.step rfl (outgoing38 r38)
  exact Reaches.stop rfl

end RegexRel.OneReader.RelationSearch
