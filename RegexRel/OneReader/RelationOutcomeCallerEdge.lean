import RegexRel.OneReader.RelationOutcomeCallerPacket

/-! Actual analyze_binary/empty_with_backend report call edges, consuming
the original config and forward graph owners. No model-provided result is
installed in the caller world. -/
namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome
open MatchRelA4BaseReport (Runtime Value)
open ReportDropJournal (Journal asValue)
open RelationValidatorCaller (reportJournal TailE3)
open RelationFrontend (configOwner)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) : s.set k v j = s j := by simp [Store.set,ne]

def install (base : World) (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  {base with call := fun name args s =>
    match name,args with
    | "report_from_binary_outcome",[query,.ref 74 [],.ref 76 [],raw,.ref 994 [],p,b,receiver] => do
      guard (ValueEquality.same receiver backendReceiver && ValueEquality.same (s backendOwner) backendValue)
      let (report,journal) ← binaryService img r enc query (s 74) (s 76) raw (s configOwner) p b
      return (report,s.set reportJournal (asValue journal))
    | "report_from_empty_outcome",[.ref 36 [],raw,.ref 994 [],p,b,receiver] => do
      guard (ValueEquality.same receiver backendReceiver && ValueEquality.same (s backendOwner) backendValue)
      let (report,journal) ← emptyService img r enc (s 36) raw (s configOwner) p b
      return (report,s.set reportJournal (asValue journal))
    | "report_from_binary_outcome",_ | "report_from_empty_outcome",_ => none
    | _,_ => base.call name args s }

theorem tailE3 {base} (e3 : TailE3 base) (img : Array String) (r : Runtime) (enc : Value → Val) :
    TailE3 (install base img r enc) := ⟨e3.continueTag,e3.breakTag,e3.tryOk,e3.tryErr,e3.fromResidual,e3.dropOwner⟩

def emptyAfter (s : Store) (out : Val × Journal) : Store :=
  ((s.set 55 (.ref 36 [])).set reportJournal (asValue out.2)).set 54 out.1
def binaryAfter (s : Store) (out : Val × Journal) : Store :=
  (((s.set 96 (.ref 74 [])).set 97 (.ref 76 [])).set reportJournal (asValue out.2)).set 95 out.1

theorem empty_edge {base img r enc s} (cfg : s 2 = .ref configOwner [])
    (receiver : s 3 = backendReceiver) (owner : s backendOwner = backendValue) :
    advance (install base img r enc) RelationValidatorCaller.emptyCode[24] s =
      (emptyService img r enc (s 36) (s 50) (s configOwner) (s 21) (s 38)).map
        (fun out => (25,emptyAfter s out)) := by
  change s 995 = backendValue at owner
  simp [advance,RelationValidatorCaller.emptyCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    install,cfg,receiver,owner,emptyAfter,guard,ValueEquality.same_iff,ss,so,Store.set,configOwner,backendOwner,backendReceiver,backendValue,reportJournal]
  cases emptyService img r enc (s 36) (s 50) (s 994) (s 21) (s 38) <;> rfl

theorem binary_edge {base img r enc s} (cfg : s 4 = .ref configOwner [])
    (receiver : s 5 = backendReceiver) (owner : s backendOwner = backendValue) :
    advance (install base img r enc) RelationValidatorCaller.binaryCode[47] s =
      (binaryService img r enc (s 1) (s 74) (s 76) (s 89) (s configOwner) (s 49) (s 78)).map
        (fun out => (48,binaryAfter s out)) := by
  change s 995 = backendValue at owner
  simp [advance,RelationValidatorCaller.binaryCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    install,cfg,receiver,owner,binaryAfter,guard,ValueEquality.same_iff,ss,so,Store.set,configOwner,backendOwner,backendReceiver,backendValue,reportJournal]
  cases binaryService img r enc (s 1) (s 74) (s 76) (s 89) (s 994) (s 49) (s 78) <;> rfl

theorem empty_keeps (s : Store) (out : Val × Journal) :
    emptyAfter s out 36 = s 36 ∧ emptyAfter s out configOwner = s configOwner ∧
    emptyAfter s out 50 = s 50 ∧ emptyAfter s out 5 = s 5 ∧
    emptyAfter s out RelationValidatorCaller.workerJournal = s RelationValidatorCaller.workerJournal ∧
    emptyAfter s out RelationValidatorCaller.validationJournal = s RelationValidatorCaller.validationJournal ∧
    emptyAfter s out RelationValidatorCaller.callerJournal = s RelationValidatorCaller.callerJournal ∧
    emptyAfter s out reportJournal = asValue out.2 ∧ emptyAfter s out 54 = out.1 := by
  simp [emptyAfter,configOwner,reportJournal,RelationValidatorCaller.workerJournal,
    RelationValidatorCaller.validationJournal,RelationValidatorCaller.callerJournal,ss,so]

theorem binary_keeps (s : Store) (out : Val × Journal) :
    binaryAfter s out 74 = s 74 ∧ binaryAfter s out 76 = s 76 ∧ binaryAfter s out configOwner = s configOwner ∧
    binaryAfter s out 89 = s 89 ∧ binaryAfter s out 34 = s 34 ∧ binaryAfter s out 19 = s 19 ∧
    binaryAfter s out RelationValidatorCaller.workerJournal = s RelationValidatorCaller.workerJournal ∧
    binaryAfter s out RelationValidatorCaller.validationJournal = s RelationValidatorCaller.validationJournal ∧
    binaryAfter s out RelationValidatorCaller.callerJournal = s RelationValidatorCaller.callerJournal ∧
    binaryAfter s out reportJournal = asValue out.2 ∧ binaryAfter s out 95 = out.1 := by
  simp [binaryAfter,configOwner,reportJournal,RelationValidatorCaller.workerJournal,
    RelationValidatorCaller.validationJournal,RelationValidatorCaller.callerJournal,ss,so]

end RegexRel.OneReader.RelationOutcomeCaller
