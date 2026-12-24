module

public import RegexRel.SourceRelation.Checked.InvocationArgs
public import RegexRel.SourceRelation.Checked.InvocationFiles

/-! An observation supplies raw arguments, the clock and one aggregate body
write. Analysis receives no reported byte, status, witness or decision. The
checker compares both output streams and the signed process status. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Record

open Command42 SourceMatch SourceMatch.Trust

structure Log where
  digests : Digests
  argv : List String
  clock : Relation42.Time
  receipt : Emit.Receipt
  stdout : ByteArray
  stderr : ByteArray
  exit : Int

structure Verdict where
  invocation : Invocation
  reply : Answer
  result : Draft

def Invocation.mode (i : Invocation) := ordinary i.rule i.json i.stats

def Verdict.frame (v : Verdict) : Frame :=
  Command42.frame v.invocation.cfg (settings v.invocation.cfg v.invocation.mode).options v.result

def Verdict.stdout (v : Verdict) : ByteArray :=
  stdoutFrame none v.frame.bytes v.frame.stdout

def Verdict.stderr (v : Verdict) : ByteArray :=
  stderrFrame v.frame.bytes v.frame.stdout

/-- A concrete valid address model for replay. The release theorems
themselves quantify over all valid builder memory. -/
def memory : BuilderDispatch.Memory := ⟨8,fun _ _ => 8,fun _ _ _ => true⟩

theorem memory_valid : memory.Valid := by
  refine ⟨by decide,by decide,fun _ _ => ?_⟩
  simp only [memory]
  decide

def host (t : Relation42.Time) (w : Emit.Receipt := .delivered) : Host :=
  {clock := t, io := ⟨fun _ => .delivered, fun _ _ => w⟩}

def predict (f : Files) (argv : List String) (t : Relation42.Time) : Option Verdict := do
  let i ← decode argv
  let (answer,draft) ← Command42.analyze f.cert memory (host t) i.cfg i.request
  return ⟨i,answer,draft⟩

def delivery (v : Verdict) (w : Emit.Receipt) : Delivered :=
  writeBody (host ⟨#[]⟩ w).io v.frame.bytes v.frame.stdout v.invocation.json v.frame.code

/-- A reported short count is strict. An abort can follow even the last
byte. Only faults with a known signed status can pass the exit check. -/
def possible (v : Verdict) : Emit.Receipt → Bool
  | .delivered => true
  | .short n => decide (n < v.frame.bytes.size)
  | .abort _ n => decide (n ≤ v.frame.bytes.size)

def agrees (r : Log) (v : Verdict) : Bool :=
  let d := delivery v r.receipt
  possible v r.receipt && decide (r.stdout = d.stdout) && decide (r.stderr = d.stderr) &&
    decide (d.exit = some r.exit)

def check (f : Files) (r : Log) : Option Verdict := do
  guard (r.digests = manifest)
  guard (r.clock.valid = true)
  let v ← predict f r.argv r.clock
  if agrees r v then some v else none

variable {f : Files} {r : Log} {v : Verdict}

theorem check_iff : check f r = some v ↔
    r.digests = manifest ∧ r.clock.valid = true ∧ predict f r.argv r.clock = some v ∧
    possible v r.receipt = true ∧ r.stdout = (delivery v r.receipt).stdout ∧
    r.stderr = (delivery v r.receipt).stderr ∧ (delivery v r.receipt).exit = some r.exit := by
  by_cases h : r.digests = manifest
  · by_cases t : r.clock.valid = true
    · cases hv : predict f r.argv r.clock with
      | none => simp [check,guard,h,t,hv]
      | some a =>
        by_cases eq : a = v
        · subst a
          simp [check,guard,h,t,hv,agrees,and_assoc]
        · simp [check,guard,h,t,hv,eq]
    · simp [check,guard,h,t]
  · simp [check,guard,h]

theorem predicted (ok : predict f r.argv r.clock = some v) :
    decode r.argv = some v.invocation ∧
    Command42.analyze f.cert memory (host r.clock) v.invocation.cfg v.invocation.request =
      some (v.reply,v.result) := by
  unfold predict at ok
  obtain ⟨i,hi,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,d⟩,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨hi,ha⟩

end RegexRel.SourceRelation.Checked.Record
