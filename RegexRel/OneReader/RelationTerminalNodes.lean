import RegexRel.OneReader.RelationTerminalServices
import RegexRel.OneReader.RelationActualReconstructBounded

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem terminalNodesLength {img q svc s r} (st : RustSearchStorage.Store q)
    (read : deref s r = some (RelationActualNodes.nodesVal (RelationKeys.encode q) st)) :
    (proofWorld img q svc).call ("Vec::<"++nodeType q++">::len") [r] s = some (.nat st.nodes.length,s) := by
  have raw : deref s r = some (.node "slice" (st.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode q)))) := read
  rw [proofWorld_other _ _ _ _ _ _ (by cases q <;> simp [nodeType,keyType]),call_nodes_len _ _ _ _ _ _ raw]
  simp

theorem terminalNodesDeref (img q svc s r) :
    (proofWorld img q svc).call ("<Vec<"++nodeType q++"> as Deref>::deref") [r] s = some (r,s) := by
  rw [proofWorld_other _ _ _ _ _ _ (by cases q <;> simp [nodeType,keyType]),call_nodes_deref]

theorem terminalReconstructCall {img q svc s r id word} (gate : RelationReconstruct.body.check img = true)
    (st : RustSearchStorage.Store q) (source : RustSearchWitness.reconstruct st id = some word)
    (read : deref s r = some (RelationActualNodes.nodesVal (RelationKeys.encode q) st))
    (enough : 4*st.nodes.length+4 ≤ svc.reconstructFuel) :
    (proofWorld img q svc).call ("analysis::reconstruct::<"++keyType q++">") [r,.nat id] s =
      some (.str (RustSearchWitness.encode word),s) := by
  rw [proofWorld_other _ _ _ _ _ _ (by cases q <;> simp [nodeType,keyType]),call_reconstruct,
    RelationActualNodes.raw_bounded gate (RelationKeys.encode q) st id word source s r read svc.reconstructFuel enough]
  rfl

end RegexRel.OneReader.RelationSearch
