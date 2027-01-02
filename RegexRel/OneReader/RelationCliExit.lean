import RegexRel.OneReader.RelationCliPolicy
import RegexRel.OneReader.RelationCliDispatchExact
import RegexRel.OneReader.MatchValidatorTail

/-! Actual CLI exit policy, u8 cast, and final retirement of report,
oriented backend and Cli (the three native drops). The policy is checked
on its own body and reads the original status even after JSON rendering. -/
namespace RegexRel.OneReader.RelationCliExit
open RelationCli (runnerBody runnerCode)
open RelationCliPolicy (rulePacket statusPacket)
open MatchCLI (CI Status)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def cliJournal : Nat := 998
def record := MatchRoute.record
def world (cli img : Array String) : World where
  tagNumber _ := 0
  const _ := none
  call name args s :=
    match name,args with
    | "policy_fails",[rule,status] =>
      (RelationCliPolicy.invoke cli img rule status).map (·,s)
    | "@drop",[.ref k [],v] =>
      some (.node "()" [],s.set cliJournal (record (s cliJournal) k v))
    | _,_ => none

structure Ready (s : Store) (ci : CI) (v : Status) : Prop where
  rule : sub (s 1) [9] = some (rulePacket ci.rule)
  status : sub (s 99) [4] = some (statusPacket v)
  value : sub (s 2) [5] = some (.int (Int.ofNat ci.value))
  owner : s 94 ≠ .released

def afterPolicy (s : Store) (ci : CI) (v : Status) : Store :=
  ((s.set 204 (rulePacket ci.rule)).set 205 (statusPacket v)).set 203 (.bool (MatchCLI.fails ci.rule v))

def beforeDrops (s : Store) (ci : CI) (v : Status) : Store :=
  let t := afterPolicy s ci v
  if MatchCLI.fails ci.rule v then
    ((t.set 207 (.int (Int.ofNat ci.value))).set 206 (.nat ci.value)).set 0 (.node "Ok" [.nat ci.value])
  else t.set 0 (.node "Ok" [.nat 0])

def retireOne (s : Store) (k : Nat) : Store :=
  (s.set cliJournal (record (s cliJournal) k (s k))).set k .released
def drops (s : Store) : Store := retireOne (retireOne (retireOne s 99) 94) 1

def exit (cli img : Array String) (s : Store) : Option Store := do
  guard (runnerBody.check cli)
  let code ← compile runnerBody.capture.text
  run (world cli img) code 7 125 s

private theorem run_step {w code p q fuel s t c}
    (at_ : code[p]? = some c) (live : c.last ≠ .ret) (moved : advance w c s = some (q,t)) :
    run w code (fuel+1) p s = run w code fuel q t := by
  unfold advance at moved
  obtain ⟨mid,body,step⟩ := Option.bind_eq_some_iff.mp moved
  simp [run,at_,live,body,step]

theorem policy_step {cli img s ci v} (ready : Ready s ci v)
    (policy : RelationCliPolicy.policyBody.check cli = true)
    (yes : RelationCliPolicy.yesBody.check cli = true) (no : RelationCliPolicy.noBody.check cli = true)
    (eq : ReportVerdictLeaf.gate img = true) :
    advance (world cli img) runnerCode[125] s = some (126,afterPolicy s ci v) := by
  let t := (s.set 204 (rulePacket ci.rule)).set 205 (statusPacket v)
  have assigned : assignAll (world cli img) s runnerCode[125].body = some t := by
    change assignAll (world cli img) s [(⟨204,[]⟩,.use (.at ⟨1,[.field 9]⟩)),
      (⟨205,[]⟩,.use (.at ⟨99,[.field 4]⟩))] = _
    simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,ready.rule,ready.status,t,Store.set,sub,put]
  rw [advance,assigned]
  change ((RelationCliPolicy.invoke cli img (rulePacket ci.rule) (statusPacket v)).map (·,t)).bind
    (fun ans => some (126,ans.2.set 203 ans.1)) = _
  rw [RelationCliPolicy.exact policy yes no eq]
  rfl

private theorem retire_exact (cli img : Array String) (s : Store) :
    run (world cli img) runnerCode 4 129 s = some (drops s) := by
  rfl

theorem exact {cli img s ci v} (ready : Ready s ci v) (gate : runnerBody.check cli = true)
    (policy : RelationCliPolicy.policyBody.check cli = true)
    (yes : RelationCliPolicy.yesBody.check cli = true) (no : RelationCliPolicy.noBody.check cli = true)
    (eq : ReportVerdictLeaf.gate img = true) :
    exit cli img s = some (drops (beforeDrops s ci v)) := by
  have code := ReportHelpers.CheckedBody.compiled gate
  simp only [exit,guard,gate,ite_true,code,Option.bind_some,bind]
  change run (world cli img) runnerCode 7 125 s = _
  rw [run_step (code:=runnerCode) (p:=125) (fuel:=6) rfl (by decide) (policy_step ready policy yes no eq)]
  let t := afterPolicy s ci v
  cases h : MatchCLI.fails ci.rule v
  · have moved : advance (world cli img) runnerCode[126] t = some (128,t) := by
      simp [t,afterPolicy,h,show runnerCode[126] = ⟨[],.switch (.at ⟨203,[]⟩) [(0,128)] (some 127)⟩ from rfl,
        advance,assignAll,End.next,Arg.eval,load,locate,sub,Store.set,truth]
    rw [run_step (code:=runnerCode) (p:=126) (fuel:=5) rfl (by decide) moved]
    have moved2 : advance (world cli img) runnerCode[128] t = some (129,t.set 0 (.node "Ok" [.nat 0])) := rfl
    rw [run_step (code:=runnerCode) (p:=128) (fuel:=4) rfl (by decide) moved2,retire_exact]
    simp [beforeDrops,h,t]
  · have moved : advance (world cli img) runnerCode[126] t = some (127,t) := by
      simp [t,afterPolicy,h,show runnerCode[126] = ⟨[],.switch (.at ⟨203,[]⟩) [(0,128)] (some 127)⟩ from rfl,
        advance,assignAll,End.next,Arg.eval,load,locate,sub,Store.set,truth]
    rw [run_step (code:=runnerCode) (p:=126) (fuel:=5) rfl (by decide) moved]
    let u := ((t.set 207 (.int (Int.ofNat ci.value))).set 206 (.nat ci.value)).set 0 (.node "Ok" [.nat ci.value])
    have read : sub (t 2) [5] = some (.int (Int.ofNat ci.value)) := by
      simpa [t,afterPolicy,Store.set] using ready.value
    have moved2 : advance (world cli img) runnerCode[127] t = some (129,u) := by
      change advance (world cli img) ⟨[(⟨207,[]⟩,.use (.at ⟨2,[.field 5]⟩)),
        (⟨206,[]⟩,.cast (.integer 8 false) (.at ⟨207,[]⟩)),
        (⟨0,[]⟩,.make "Ok" [.at ⟨206,[]⟩])],.goto 129⟩ t = _
      have fit := ci.fits
      have modEq : (ci.value : Int) % 256 = (ci.value : Int) :=
        Int.emod_eq_of_lt (Int.ofNat_nonneg _) (by omega)
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,read,Cast.eval,modEq,u]
    rw [run_step (code:=runnerCode) (p:=127) (fuel:=4) rfl (by decide) moved2,retire_exact]
    simp [beforeDrops,h,t,u]

theorem outcome_model (s : Store) (ci : CI) (v : Status) :
    drops (beforeDrops s ci v) 0 = .node "Ok" [.nat (MatchCLI.exitCode ci v).toNat] ∧
    drops (beforeDrops s ci v) 99 = .released ∧ drops (beforeDrops s ci v) 94 = .released ∧
    drops (beforeDrops s ci v) 1 = .released ∧
    drops (beforeDrops s ci v) cliJournal =
      record (record (record (s cliJournal) 99 (s 99)) 94 (s 94)) 1 (s 1) := by
  rw [MatchCLI.exit_value]
  cases h : MatchCLI.fails ci.rule v <;>
    simp [drops,retireOne,beforeDrops,afterPolicy,Store.set,cliJournal,h]

end RegexRel.OneReader.RelationCliExit
