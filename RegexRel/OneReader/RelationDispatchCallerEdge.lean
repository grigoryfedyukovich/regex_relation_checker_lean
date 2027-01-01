import RegexRel.OneReader.RelationDispatchPublic
import RegexRel.OneReader.RelationFrontendBinary

/-! Exact call edges from the canonical funded relation frontends into
the actual default trait and Automata searches. A refused worker refuses
this very edge. Borrowed graph, expression, and Config owners are
exactly the owners selected by the pinned caller. -/
namespace RegexRel.OneReader.RelationDispatch
open RustSearchMachine (ProductQuery Query)
open RustNfaArena (Nfa)
open RelationFrontend (BinaryReady EmptyReady FrontendPlan binaryWorkerBorrowed emptyWorkerBorrowed
  binaryWorkerBorrowed_exact emptyWorkerBorrowed_exact)
open RelationSearch (Services graph deref)
open RelationValidatorCaller (binaryCode emptyCode workerJournal TailE3)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def binaryAfterWorker (t : Store) (budget raw journal : Val) : Store :=
  (((binaryWorkerBorrowed t budget).set workerJournal journal).set 89 raw)
def emptyAfterWorker (t : Store) (budget raw journal : Val) : Store :=
  (((emptyWorkerBorrowed t budget).set workerJournal journal).set 50 raw)

theorem installWorkerE3 {base : World} (e3 : TailE3 base) (img : Array String) (svc : Services) (fuel : Nat) :
    TailE3 (installWorker base img svc fuel) := by
  exact ⟨e3.continueTag,e3.breakTag,e3.tryOk,e3.tryErr,e3.fromResidual,e3.dropOwner⟩

theorem binaryWorkerEdge {base img svc fuel cfg form plan parse build s t q l r le re lg rg budget ln rn}
    (ready : BinaryReady s t q l r cfg form backendReceiver le re
      (BuilderEntry.encodeNfa lg) (BuilderEntry.encodeNfa rg) budget ln rn parse build)
    (receiver : s backendOwner = backendValue)
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true) :
    advance (RelationFrontend.world (installWorker base img svc fuel) img cfg form plan parse build)
      binaryCode[45] t =
      (workerRun img svc fuel (.product q lg rg) budget).map
        (fun (raw,j) => (47,binaryAfterWorker t budget raw j)) := by
  let w := RelationFrontend.world (installWorker base img svc fuel) img cfg form plan parse build
  let u := binaryWorkerBorrowed t budget
  have assigned : assignAll w t binaryCode[45].body = some u :=
    binaryWorkerBorrowed_exact w t budget ready.remaining
  change s 995 = backendValue at receiver
  have rcv : deref u backendRef = some backendValue := by
    simp [u,binaryWorkerBorrowed,deref,sub,backendRef,backendOwner,Store.set,ready.backendOwner,receiver]
  have left : graph u (.ref 74 []) = some lg := by
    apply RelationSearch.graph_exact
    simp [u,binaryWorkerBorrowed,deref,sub,Store.set,ready.graphLeft]
  have right : graph u (.ref 76 []) = some rg := by
    apply RelationSearch.graph_exact
    simp [u,binaryWorkerBorrowed,deref,sub,Store.set,ready.graphRight]
  have config : deref u (.ref 86 []) = some budget := by
    simp [u,binaryWorkerBorrowed,deref,sub,Store.set]
  have called : w.call "<dyn RelationBackend as RelationBackend>::analyze_binary_expr"
      [backendReceiver,RelationValidator.queryValue q,.ref 19 [],.ref 34 [],.ref 74 [],.ref 76 [],.ref 86 []] u =
      (workerRun img svc fuel (.product q lg rg) budget).map
        (fun (raw,j) => (raw,u.set workerJournal j)) := by
    change (installWorker base img svc fuel).call "<dyn RelationBackend as RelationBackend>::analyze_binary_expr"
      [backendReceiver,RelationValidator.queryValue q,.ref 19 [],.ref 34 [],.ref 74 [],.ref 76 [],.ref 86 []] u = _
    unfold backendReceiver
    rw [binaryDispatch_exact traitOk implOk rcv,callProduct_exact left right config]
  have receiver' : u 5 = backendReceiver := by simp [u,binaryWorkerBorrowed,Store.set,ready.backend]
  have query : u 1 = RelationValidator.queryValue q := by simp [u,binaryWorkerBorrowed,Store.set,ready.query]
  have a : u 90 = .ref 19 [] := by simp [u,binaryWorkerBorrowed,Store.set]
  have b : u 91 = .ref 34 [] := by simp [u,binaryWorkerBorrowed,Store.set]
  have c : u 92 = .ref 74 [] := by simp [u,binaryWorkerBorrowed,Store.set]
  have d : u 93 = .ref 76 [] := by simp [u,binaryWorkerBorrowed,Store.set]
  have e : u 94 = .ref 86 [] := by simp [u,binaryWorkerBorrowed,Store.set]
  change advance w binaryCode[45] t = _
  rw [advance,assigned]
  simp [binaryCode,End.next,Arg.eval,load,locate,walk,sub,store,put,receiver',query,a,b,c,d,e,called]
  cases workerRun img svc fuel (.product q lg rg) budget with
  | none => rfl
  | some ans => cases ans; rfl

theorem emptyWorkerEdge {base img svc fuel cfg form plan parse build s t pattern expr g budget n}
    (ready : EmptyReady s t pattern cfg form backendReceiver expr (BuilderEntry.encodeNfa g) budget n parse build)
    (receiver : s backendOwner = backendValue)
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true) :
    advance (RelationFrontend.world (installWorker base img svc fuel) img cfg form plan parse build)
      emptyCode[22] t =
      (workerRun img svc fuel (.single g) budget).map
        (fun (raw,j) => (24,emptyAfterWorker t budget raw j)) := by
  let w := RelationFrontend.world (installWorker base img svc fuel) img cfg form plan parse build
  let u := emptyWorkerBorrowed t budget
  have assigned : assignAll w t emptyCode[22].body = some u :=
    emptyWorkerBorrowed_exact w t budget ready.remaining
  change s 995 = backendValue at receiver
  have rcv : deref u backendRef = some backendValue := by
    simp [u,emptyWorkerBorrowed,deref,sub,backendRef,backendOwner,Store.set,ready.backendOwner,receiver]
  have nfa : graph u (.ref 36 []) = some g := by
    apply RelationSearch.graph_exact
    simp [u,emptyWorkerBorrowed,deref,sub,Store.set,ready.graph]
  have config : deref u (.ref 47 []) = some budget := by
    simp [u,emptyWorkerBorrowed,deref,sub,Store.set]
  have called : w.call "<dyn RelationBackend as RelationBackend>::analyze_empty_expr"
      [backendReceiver,.ref 5 [],.ref 36 [],.ref 47 []] u =
      (workerRun img svc fuel (.single g) budget).map
        (fun (raw,j) => (raw,u.set workerJournal j)) := by
    change (installWorker base img svc fuel).call "<dyn RelationBackend as RelationBackend>::analyze_empty_expr"
      [backendReceiver,.ref 5 [],.ref 36 [],.ref 47 []] u = _
    unfold backendReceiver
    rw [emptyDispatch_exact traitOk implOk rcv,callSingle_exact nfa config]
  have receiver' : u 3 = backendReceiver := by simp [u,emptyWorkerBorrowed,Store.set,ready.backend]
  have a : u 51 = .ref 5 [] := by simp [u,emptyWorkerBorrowed,Store.set]
  have b : u 52 = .ref 36 [] := by simp [u,emptyWorkerBorrowed,Store.set]
  have c : u 53 = .ref 47 [] := by simp [u,emptyWorkerBorrowed,Store.set]
  change advance w emptyCode[22] t = _
  rw [advance,assigned]
  simp [emptyCode,End.next,Arg.eval,load,locate,walk,sub,store,put,receiver',a,b,c,called]
  cases workerRun img svc fuel (.single g) budget with
  | none => rfl
  | some ans => cases ans; rfl

end RegexRel.OneReader.RelationDispatch
