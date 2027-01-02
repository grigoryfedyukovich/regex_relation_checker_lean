import RegexRel.OneReader.ReportHelpers
import RegexRel.OneReader.ValueCallAudit

/-! The pinned two-block default Match method and its call audit.
The method has the same definitions as BuilderDefault, isolated from
the NFA worker so this audit can check the call boundary on its own. -/

namespace RegexRel.OneReader.ClosedCli.DefaultMethod
open ReportHelpers (CheckedBody)

def body : CheckedBody where
  capture := ⟨6592,6600,
    "fn RelationBackend::match_input(_1: &Self, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {",
    [([], "_0 = nfa_match_input(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"),
     ([], "return;")]⟩
  code := [⟨[], .call ⟨0,[]⟩ "nfa_match_input" [.at ⟨3,[]⟩,.at ⟨4,[]⟩,.at ⟨5,[]⟩] 1⟩,⟨[],.ret⟩]

abbrev Service := Val → Val → Val → Option (Val × Val)

def frame (receiver expr graph subject cfg : Val) : Store
  | 1 => receiver
  | 2 => expr
  | 3 => graph
  | 4 => subject
  | 5 => cfg
  | _ => .released

def world (service : Service) : World :=
  ⟨fun _ => 0, fun _ => none, fun name args s => match name,args with
    | "nfa_match_input",[g,subject,cfg] => (service g subject cfg).map fun (v,events) => (v,s.set 94 events)
    | _,_ => none⟩

def forward (img : Array String) (service : Service) (receiver expr graph subject cfg : Val) : Option (Val × Val) := do
  guard (body.check img)
  let lowered ← compile body.capture.text
  let out ← run (world service) lowered lowered.length 0 (frame receiver expr graph subject cfg)
  return (out 0,out 94)

theorem forward_exact {img : Array String} (ok : body.check img = true)
    (service : Service) (receiver expr graph subject cfg : Val) :
    forward img service receiver expr graph subject cfg = service graph subject cfg := by
  simp only [forward, guard, ok, ite_true, body.compiled ok]
  cases h : service graph subject cfg <;>
    simp [body, run, assignAll, End.next, world, frame, Arg.eval, load, locate,
      sub, store, put, Store.set, h]

theorem forward_refused {img : Array String} (bad : body.check img = false)
    (service : Service) (receiver expr graph subject cfg : Val) :
    forward img service receiver expr graph subject cfg = none := by
  simp [forward,guard,bad]

end RegexRel.OneReader.ClosedCli.DefaultMethod

namespace RegexRel.OneReader.ClosedCli
open ValueMemory (CallRecord runCalls)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem default_match_audit {img service receiver expr graph subject cfg result journal}
    (ran : DefaultMethod.forward img service receiver expr graph subject cfg = some (result,journal)) :
    DefaultMethod.body.check img = true ∧
    ∃ out calls,
      runCalls (DefaultMethod.world service) DefaultMethod.body.code 2 0
        (DefaultMethod.frame receiver expr graph subject cfg) = some (out,calls) ∧
      out 0 = result ∧ out 94 = journal ∧
      calls.map (fun call => (call.name,call.args)) = [("nfa_match_input",[graph,subject,cfg])] ∧
      ∀ c ∈ calls, c.Exact (DefaultMethod.world service) := by
  have body : DefaultMethod.body.check img = true := by
    cases yes : DefaultMethod.body.check img
    · rw [DefaultMethod.forward_refused yes] at ran
      contradiction
    · rfl
  have answer := (DefaultMethod.forward_exact body service receiver expr graph subject cfg).symm.trans ran
  simp only [DefaultMethod.forward,guard,body,ite_true,ReportHelpers.CheckedBody.compiled body,
    Pure.pure,Bind.bind,Option.bind_some] at ran
  change ((run (DefaultMethod.world service) DefaultMethod.body.code 2 0
    (DefaultMethod.frame receiver expr graph subject cfg)).bind
      (fun out => some (out 0,out 94))) = some (result,journal) at ran
  obtain ⟨out,ran,fields⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨calls,audit,exactCalls⟩ := ValueMemory.runCalls_exists ran
  obtain ⟨value,events⟩ := Prod.mk.inj (Option.some.inj fields)
  let packets : Option (Store × List CallRecord) → Option (List (String × List Val)) :=
    fun result => result.map (fun pair => pair.2.map (fun call => (call.name,call.args)))
  have erased : packets (runCalls (DefaultMethod.world service) DefaultMethod.body.code 2 0
      (DefaultMethod.frame receiver expr graph subject cfg)) =
      some [("nfa_match_input",[graph,subject,cfg])] := by
    simp [packets,runCalls,ValueMemory.recordedNext,DefaultMethod.world,DefaultMethod.body,
      DefaultMethod.frame,assignAll,Arg.eval,load,locate,sub,store,put,answer]
  have named := Option.some.inj ((congrArg packets audit).symm.trans erased)
  exact ⟨body,out,calls,audit,value,events,named,exactCalls⟩

end RegexRel.OneReader.ClosedCli
