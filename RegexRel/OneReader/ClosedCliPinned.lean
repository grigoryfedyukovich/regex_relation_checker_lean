import RegexRel.OneReader.ClosedCliBlocks
import RegexRel.OneReader.RelationCliCode

/-! Static checks on the captured whole CLI body. The supported regions
cover startup, public dispatch, report publication and final retirement. -/

namespace RegexRel.OneReader.ClosedCli
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

def matchName := "analyze_match_with_backend"
def emptyName := "analyze_empty_with_backend"
def binaryName := "analyze_binary_with_backend"
def derefName := "<std::string::String as Deref>::deref"

def mapReportName :=
  "Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>"
def reportBranchName :=
  "<Result<regexrel::Report, (u8, std::string::String)> as Try>::branch"
def residualName :=
  "<Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual"

def mapJsonName :=
  "Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>"
def stringBranchName :=
  "<Result<std::string::String, (u8, std::string::String)> as Try>::branch"
def unitBranchName :=
  "<Result<(), (u8, std::string::String)> as Try>::branch"

/-- Blocks executed by startup on the ordinary Automata Forward route. -/
def startupPCs : List Nat :=
  [0,1,2,3,4,6,8,9,10,11,12,23,32,33,35,40,41,44,45,46,47,48,49,64,65,66]

def startupNames : List String :=
  startupPCs.flatMap fun pc => (runnerCode[pc]?.map (fun c => endCalls c.last)).getD []

def checkBlocks (pcs : List Nat) (check : Nat → Code → Bool) : Bool :=
  pcs.all fun pc => (runnerCode[pc]?.map (check pc)).getD false

theorem checkedBlock {pcs check p c} (checked : checkBlocks pcs check = true)
    (member : p ∈ pcs) (found : runnerCode[p]? = some c) : check p c = true := by
  have checkAt := List.all_eq_true.mp checked p member
  simpa [found] using checkAt

/-- Common numeric bound for dispatch slices. A stop block can be named by
the captured switch but cannot advance, and all non-stop successors stay
within this portion of the function. -/
def dispatchPCs : List Nat := 5 :: List.range' 67 16

def dispatchCalls := [emptyName,binaryName,matchName,derefName]

def dispatchCheck (p : Nat) (c : Code) : Bool :=
  (p == 67 || c.body.all (plainRhs [] ∘ Prod.snd)) &&
    (endArgs c.last).all (plainArg []) &&
    (endCalls c.last).all dispatchCalls.contains &&
    (targets c.last).all (83 :: dispatchPCs).contains &&
    !(targets c.last).contains 67

theorem dispatch_static : checkBlocks dispatchPCs dispatchCheck = true := by decide +kernel

def suffixPCs : List Nat := 5 :: List.range' 83 54

def reportConstants : List String :=
  ["render_analysis_error","ZeroSized: {closure@src/main.rs:554:70: 554:77}"]

def branchWriter : Nat → Option (Nat × String)
  | 85 => some (100,reportBranchName)
  | 92 => some (139,stringBranchName)
  | 99 => some (152,unitBranchName)
  | 103 => some (159,unitBranchName)
  | _ => none

def branchNames : List String := [reportBranchName,stringBranchName,unitBranchName]

def writesBranch (c : Code) (q : Nat) : Bool :=
  match branchWriter q with
  | none => true
  | some (n,name) =>
    match c.last with
    | .call dest fn _ next => decide (dest = ⟨n,[]⟩) && (fn == name) &&
      (next == q) && branchNames.contains name
    | _ => false

def discBody (n : Nat) : List (Loc × Rhs) → Bool
  | [(_, .disc loc)] => decide (loc = ⟨n,[]⟩)
  | _ => false

def readsBranch (p : Nat) (c : Code) : Bool :=
  match branchWriter p with
  | none => c.body.all (plainRhs reportConstants ∘ Prod.snd)
  | some (n,_) => discBody n c.body

def suffixCheck (p : Nat) (c : Code) : Bool :=
  readsBranch p c &&
    (endArgs c.last).all (plainArg reportConstants) &&
    (endCalls c.last).all (fun name => !startupNames.contains name &&
      !([matchName,emptyName,binaryName] : List String).contains name) &&
    (targets c.last).all (fun q => suffixPCs.contains q && writesBranch c q)

theorem suffixStatic : checkBlocks suffixPCs suffixCheck = true := by decide +kernel

def exitPCs : List Nat := 136 :: List.range' 125 7
def exitCalls : List String := ["policy_fails","@drop"]

def exitCheck (_ : Nat) (c : Code) : Bool :=
  c.body.all (plainRhs [] ∘ Prod.snd) &&
    (endArgs c.last).all (plainArg []) &&
    (endCalls c.last).all exitCalls.contains &&
    (targets c.last).all exitPCs.contains

theorem exitStatic : checkBlocks exitPCs exitCheck = true := by decide +kernel

theorem compiled_length {cli : Array String} (gate : runnerBody.check cli = true) :
    (compile runnerBody.capture.text).map List.length = some 137 := by
  rw [ReportHelpers.CheckedBody.compiled gate]
  rfl

end RegexRel.OneReader.ClosedCli
