import RegexRel.OneReader.RelationCliCode
import RegexRel.OneReader.ReportVerdictLeaf

/-! Actual policy_fails, its two enum promotions, and the reached CLI
exit-code tail. PartialEq is the checked library-derived verdict body;
ne is the E3 default method applying Not to that result. -/
namespace RegexRel.OneReader.RelationCliPolicy
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open MatchCLI (Rule Status)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
def policyCapture : Capture := ⟨20787,20800,
  "fn policy_fails(_1: FailOn, _2: Verdict) -> bool {",
  [(["_3 = discriminant(_1);"], "switchInt(move _3) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_7 = &_2;", "_8 = const policy_fails::promoted[0];"], "_0 = <Verdict as PartialEq>::ne(move _7, move _8) -> [return: bb8, unwind unreachable];"),
   (["_6 = discriminant(_2);"], "switchInt(move _6) -> [2: bb7, 3: bb7, otherwise: bb6];"),
   (["_4 = &_2;", "_5 = const policy_fails::promoted[1];"], "_0 = <Verdict as PartialEq>::eq(move _4, move _5) -> [return: bb8, unwind unreachable];"),
   (["_0 = const false;"], "goto -> bb8;"),
   (["_0 = const false;"], "goto -> bb8;"),
   (["_0 = const true;"], "goto -> bb8;"),
   ([], "return;")]⟩
def yesCapture : Capture := ⟨20846,20850,
  "const policy_fails::promoted[0]: &Verdict = {",
  [(["_1 = Yes;", "_0 = &_1;"], "return;")]⟩
def noCapture : Capture := ⟨20857,20861,
  "const policy_fails::promoted[1]: &Verdict = {",
  [(["_1 = No;", "_0 = &_1;"], "return;")]⟩

def atLoc (n : Nat) : Arg := .at ⟨n,[]⟩
def pairCode (tag : String) : List Code :=
  [⟨[(⟨1,[]⟩,.make tag []),(⟨0,[]⟩,.ref ⟨1,[]⟩)],.ret⟩]
def policyCode : List Code :=
  [⟨[(⟨3,[]⟩,.disc ⟨1,[]⟩)],.switch (atLoc 3) [(0,5),(1,4),(2,3),(3,2)] (some 1)⟩,
   ⟨[],.stop⟩,
   ⟨[(⟨7,[]⟩,.ref ⟨2,[]⟩),(⟨8,[]⟩,.use (.named "policy_fails::promoted[0]"))],
      .call ⟨0,[]⟩ "<Verdict as PartialEq>::ne" [atLoc 7,atLoc 8] 8⟩,
   ⟨[(⟨6,[]⟩,.disc ⟨2,[]⟩)],.switch (atLoc 6) [(2,7),(3,7)] (some 6)⟩,
   ⟨[(⟨4,[]⟩,.ref ⟨2,[]⟩),(⟨5,[]⟩,.use (.named "policy_fails::promoted[1]"))],
      .call ⟨0,[]⟩ "<Verdict as PartialEq>::eq" [atLoc 4,atLoc 5] 8⟩,
   ⟨[(⟨0,[]⟩,.use (.bool false))],.goto 8⟩,
   ⟨[(⟨0,[]⟩,.use (.bool false))],.goto 8⟩,
   ⟨[(⟨0,[]⟩,.use (.bool true))],.goto 8⟩,
   ⟨[],.ret⟩]
def policyBody : CheckedBody := ⟨policyCapture,policyCode⟩
def yesBody : CheckedBody := ⟨yesCapture,pairCode "Yes"⟩
def noBody : CheckedBody := ⟨noCapture,pairCode "No"⟩
#guard decide (compile policyCapture.text = some policyCode)
#guard decide (compile yesCapture.text = some (pairCode "Yes"))
#guard decide (compile noCapture.text = some (pairCode "No"))

def rulePacket : Rule → Val
  | .never => .node "Never" []
  | .no => .node "No" []
  | .unknown => .node "Unknown" []
  | .nonYes => .node "NonYes" []
def statusTag : Status → String
  | .yes => "Yes" | .no => "No" | .unknown => "Unknown" | .unsupported => "Unsupported"
def statusPacket (v : Status) : Val := .node (statusTag v) []
def ruleTag : String → Nat
  | "Never" => 0 | "Yes" => 0 | "No" => 1 | "Unknown" => 2 | "NonYes" => 3 | "Unsupported" => 3 | _ => 4

def seed : Store := fun _ => .released
def promotion (cli : Array String) (body : CheckedBody) : Option Val := do
  guard (body.check cli)
  let code ← compile body.capture.text
  let t ← run ⟨ruleTag,fun _ => none,fun _ _ _ => none⟩ code 1 0 seed
  let .ref root path := t 0 | none
  sub (t root) path

theorem yes_exact {cli} (ok : yesBody.check cli = true) : promotion cli yesBody = some (.node "Yes" []) := by
  simp [promotion,guard,ok,ReportHelpers.CheckedBody.compiled ok]
  rfl
theorem no_exact {cli} (ok : noBody.check cli = true) : promotion cli noBody = some (.node "No" []) := by
  simp [promotion,guard,ok,ReportHelpers.CheckedBody.compiled ok]
  rfl

def checkedPair (img : Array String) (name : String) (args : List Val) (s : Store) : Option (Val × Store) := do
  let (a,b) ← ReportVerdictLeaf.readPair s args
  let .bool eq ← ReportVerdictLeaf.checkPair img a b | none
  if name = "<Verdict as PartialEq>::eq" then some (.bool eq,s)
  else if name = "<Verdict as PartialEq>::ne" then some (.bool (!eq),s)
  else none

def world (img : Array String) : World :=
  ⟨ruleTag,fun n => if n == "policy_fails::promoted[0]" then some (.ref 20 [])
    else if n == "policy_fails::promoted[1]" then some (.ref 21 []) else none,
    checkedPair img⟩

def frame (rule status yes no : Val) : Store :=
  (((seed.set 1 rule).set 2 status).set 20 yes).set 21 no

def invoke (cli img : Array String) (rule status : Val) : Option Val := do
  let .node a [] := rule | none
  let .node b [] := status | none
  guard (["Never","No","Unknown","NonYes"].contains a && ["Yes","No","Unknown","Unsupported"].contains b)
  let yes ← promotion cli yesBody
  let no ← promotion cli noBody
  policyBody.invoke cli (world img) (frame rule status yes no)

theorem comparison_exact {img} (ok : ReportVerdictLeaf.gate img = true) (v : Status) (withYes : Bool)
    (s : Store) (args : List Val)
    (read : ReportVerdictLeaf.readPair s args = some ((statusTag v),if withYes then "Yes" else "No")) :
    checkedPair img (if withYes then "<Verdict as PartialEq>::ne" else "<Verdict as PartialEq>::eq") args s =
      some (.bool (if withYes then v != .yes else v == .no),s) := by
  have ha : ReportVerdictLeaf.validTag (statusTag v) := by cases v <;> decide
  have hb : ReportVerdictLeaf.validTag (if withYes then "Yes" else "No") := by cases withYes <;> decide
  unfold checkedPair
  rw [read]
  change (ReportVerdictLeaf.checkPair img (statusTag v) (if withYes then "Yes" else "No")).bind _ = _
  rw [ReportVerdictLeaf.checkPair_exact ok ha hb]
  cases v <;> cases withYes <;> rfl

theorem exact {cli img} (policy : policyBody.check cli = true)
    (yes : yesBody.check cli = true) (no : noBody.check cli = true) (eq : ReportVerdictLeaf.gate img = true)
    (rule : Rule) (v : Status) :
    invoke cli img (rulePacket rule) (statusPacket v) = some (.bool (MatchCLI.fails rule v)) := by
  have c (x : Status) (b : Bool) (s : Store) (args : List Val)
    (read : ReportVerdictLeaf.readPair s args = some ((statusTag x),if b then "Yes" else "No")) :=
      comparison_exact eq x b s args read
  have start : invoke cli img (rulePacket rule) (statusPacket v) =
      policyBody.invoke cli (world img) (frame (rulePacket rule) (statusPacket v) (.node "Yes" []) (.node "No" [])) := by
    cases rule <;> cases v <;> simp [invoke,rulePacket,statusPacket,statusTag,guard,yes_exact yes,no_exact no]
  rw [start,ReportHelpers.CheckedBody.invoke_eq policy]
  cases rule with
  | never => cases v <;> rfl
  | unknown => cases v <;> rfl
  | no =>
    let s := frame (rulePacket .no) (statusPacket v) (.node "Yes" []) (.node "No" [])
    let t := ((s.set 3 (.nat 1)).set 4 (.ref 2 [])).set 5 (.ref 21 [])
    have h := c v false t [.ref 2 [],.ref 21 []] (by rfl)
    change checkedPair img "<Verdict as PartialEq>::eq" [.ref 2 [],.ref 21 []] t = _ at h
    change (run (world img) policyCode 9 0 s).map (· 0) = _
    have step : run (world img) policyCode 9 0 s =
      ((checkedPair img "<Verdict as PartialEq>::eq" [.ref 2 [],.ref 21 []] t).bind
        (fun ans => do let u ← store ans.2 ⟨0,[]⟩ ans.1; pure (8,u))).bind
          (fun z => run (world img) policyCode 7 z.1 z.2) := by rfl
    rw [step,h]
    rfl
  | nonYes =>
    let s := frame (rulePacket .nonYes) (statusPacket v) (.node "Yes" []) (.node "No" [])
    let t := ((s.set 3 (.nat 3)).set 7 (.ref 2 [])).set 8 (.ref 20 [])
    have h := c v true t [.ref 2 [],.ref 20 []] (by rfl)
    change checkedPair img "<Verdict as PartialEq>::ne" [.ref 2 [],.ref 20 []] t = _ at h
    change (run (world img) policyCode 9 0 s).map (· 0) = _
    have step : run (world img) policyCode 9 0 s =
      ((checkedPair img "<Verdict as PartialEq>::ne" [.ref 2 [],.ref 20 []] t).bind
        (fun ans => do let u ← store ans.2 ⟨0,[]⟩ ans.1; pure (8,u))).bind
          (fun z => run (world img) policyCode 7 z.1 z.2) := by rfl
    rw [step,h]
    rfl

end RegexRel.OneReader.RelationCliPolicy
