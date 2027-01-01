import RegexRel.OneReader.RelationKeyService
import RegexRel.OneReader.WorkerGraphFrontend

/-! Shared actual graph service for the two relation loops. It reads
the graph and subset from the actual caller reference path, decodes the
graph packet, then executes the already checked NFA body. All three
operations use the same service and the tight value-level capacity. -/
namespace RegexRel.OneReader.RelationSearch
open RustNfaArena
open RustSearchMachine (Query Key Side)
open TimedWorker (vec getVec decodeBuilderGraph compiledStart compiledStep compiledAccept
  NfaChecks graphReserve decodeBuilderGraph_exact)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def deref (s : Store) : Val → Option Val
  | .ref root path => sub (s root) path
  | _ => none

def graph (s : Store) (v : Val) : Option Nfa :=
  (deref s v).bind decodeBuilderGraph

def ids (s : Store) (v : Val) : Option (List Nat) :=
  (deref s v).bind getVec

def startCall (img : Array String) (s : Store) (r : Val) : Option Val := do
  let g ← graph s r
  let ks ← compiledStart img g g.states.length
  return vec ks

def stepCall (img : Array String) (s : Store) (r key : Val) (c : Char) : Option Val := do
  let g ← graph s r
  let k ← ids s key
  let ks ← compiledStep img g g.states.length k c
  return vec ks

def acceptCall (img : Array String) (s : Store) (r key : Val) : Option Val := do
  let g ← graph s r
  let k ← ids s key
  let b ← compiledAccept img g k
  return .bool b

theorem graph_exact {s : Store} {r : Val} {g : Nfa}
    (reads : deref s r = some (BuilderEntry.encodeNfa g)) : graph s r = some g := by
  simp [graph,reads,decodeBuilderGraph_exact]

theorem ids_exact {s : Store} {r : Val} {ks : List Nat}
    (reads : deref s r = some (vec ks)) : ids s r = some ks := by
  simp [ids,reads]

theorem startCall_exact {img : Array String} (gate : NfaChecks img)
    {s : Store} {r : Val} {g : Nfa}
    (reads : deref s r = some (BuilderEntry.encodeNfa g)) (valid : NfaWF (graphReserve g) g) :
    startCall img s r = (RustNfaStep.startSubset g g.states.length).map vec := by
  simp [startCall,graph_exact reads,TimedWorker.compiledStart_exact gate valid _ (Nat.le_refl _)]
  cases RustNfaStep.startSubset g g.states.length <;> rfl

theorem stepCall_exact {img : Array String} (gate : NfaChecks img)
    {s : Store} {r k : Val} {g : Nfa} {ks : List Nat}
    (reads : deref s r = some (BuilderEntry.encodeNfa g))
    (subread : deref s k = some (vec ks)) (valid : NfaWF (graphReserve g) g)
    (canonical : RustNfaSubset.Canonical g.states.length ks) (c : Char) :
    stepCall img s r k c = (RustNfaStep.step g g.states.length ks (RustDebugChar.ofChar c)).map vec := by
  simp [stepCall,graph_exact reads,ids_exact subread,
    TimedWorker.compiledStep_exact gate valid _ (Nat.le_refl _) ks canonical c]
  cases RustNfaStep.step g g.states.length ks (RustDebugChar.ofChar c) <;> rfl

theorem acceptCall_exact {img : Array String} (gate : NfaChecks img)
    {s : Store} {r k : Val} {g : Nfa} {ks : List Nat}
    (reads : deref s r = some (BuilderEntry.encodeNfa g))
    (subread : deref s k = some (vec ks))
    (canonical : RustNfaSubset.Canonical g.states.length ks) :
    acceptCall img s r k = (RustNfaSubset.accepting g ks).map Val.bool := by
  simp [acceptCall,graph_exact reads,ids_exact subread,
    TimedWorker.compiledAccept_exact gate g ks canonical]
  cases RustNfaSubset.accepting g ks <;> rfl

def tightSide (g : Nfa) (valid : NfaWF (graphReserve g) g) : Side g :=
  ⟨graphReserve g,g.states.length,valid,Nat.le_refl _⟩

end RegexRel.OneReader.RelationSearch
