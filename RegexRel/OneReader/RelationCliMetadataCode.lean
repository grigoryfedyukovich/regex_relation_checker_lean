import RegexRel.OneReader.RelationCliMetadataCapture

namespace RegexRel.OneReader.RelationCliMetadata
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

inductive Meta where
  | name | version | orientation | witnessOrder
  deriving DecidableEq, Repr

def loadInner (slot : Nat) : Loc × Rhs := (⟨slot,[]⟩,.use (.at ⟨1,[.deref,.field 0]⟩))
def metaCall (dest : Nat) (method : String) (slot next : Nat) : End :=
  .call ⟨dest,[]⟩ ("<dyn RelationBackend as RelationBackend>::"++method) [.at ⟨slot,[]⟩] next

def nameCode : List Code := [⟨[loadInner 2],metaCall 0 "name" 2 1⟩,⟨[],.ret⟩]
def versionCode : List Code := [⟨[loadInner 2],metaCall 0 "version" 2 1⟩,⟨[],.ret⟩]
def orientHead : Code := ⟨[(⟨2,[]⟩,.disc ⟨1,[.deref,.field 1]⟩)],.switch (.at ⟨2,[]⟩) [(0,4),(1,3),(2,2)] (some 1)⟩
def orientationCode : List Code := [orientHead,⟨[],.stop⟩,
  ⟨[(⟨0,[]⟩,.use (.str "auto"))],.goto 5⟩,⟨[(⟨0,[]⟩,.use (.str "reversed"))],.goto 5⟩,
  ⟨[loadInner 3],metaCall 0 "orientation" 3 5⟩,⟨[],.ret⟩]
def witnessOrderCode : List Code := [orientHead,⟨[],.stop⟩,
  ⟨[loadInner 8],metaCall 5 "witness_order" 8 5⟩,⟨[loadInner 9],metaCall 0 "reversed_witness_order" 9 10⟩,
  ⟨[loadInner 10],metaCall 0 "witness_order" 10 10⟩,
  ⟨[(⟨4,[]⟩,.ref ⟨5,[]⟩),loadInner 11],metaCall 7 "reversed_witness_order" 11 6⟩,
  ⟨[(⟨6,[]⟩,.ref ⟨7,[]⟩)],.call ⟨3,[]⟩ "<&str as PartialEq>::eq" [.at ⟨4,[]⟩,.at ⟨6,[]⟩] 7⟩,
  ⟨[],.switch (.at ⟨3,[]⟩) [(0,9)] (some 8)⟩,
  ⟨[loadInner 12],metaCall 0 "witness_order" 12 10⟩,
  ⟨[(⟨0,[]⟩,.use (.str "shortest_codepoint_length_then_orientation_specific_tie_break"))],.goto 10⟩,
  ⟨[],.ret⟩]

def Meta.body : Meta → CheckedBody
  | .name => ⟨nameCapture,nameCode⟩
  | .version => ⟨versionCapture,versionCode⟩
  | .orientation => ⟨orientationCapture,orientationCode⟩
  | .witnessOrder => ⟨witnessOrderCapture,witnessOrderCode⟩

#guard decide (compile nameCapture.text = some nameCode)
#guard decide (compile versionCapture.text = some versionCode)
#guard decide (compile orientationCapture.text = some orientationCode)
#guard decide (compile witnessOrderCapture.text = some witnessOrderCode)

end RegexRel.OneReader.RelationCliMetadata
