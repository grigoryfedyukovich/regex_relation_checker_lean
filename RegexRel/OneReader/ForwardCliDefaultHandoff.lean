import RegexRel.OneReader.ForwardCliDefaultInstallation
import RegexRel.OneReader.ForwardCliRecords
import RegexRel.OneReader.NoClonesReplay

/-! Both the default reference runner and its installed interpreter
record exactly one public analysis call. Its arguments come from the
reached terminator, including the live owner and configuration loan. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup
open ClosedCli
open ValueMemory (CallRecord runCalls runCalls_exists runCalls_exact runCalls_name_in_code recordedNext)
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def callPC : Dispatch.Command → Nat
  | .empty .. => 74
  | .membership .. => 76
  | .overlap .. => 78
  | .inclusion .. => 80
  | .equivalence .. => 82

def dispatchCost : Dispatch.Command → Nat
  | .empty .. => 3
  | _ => 4

def packetRecord (frame : Store) (cmd : Dispatch.Command) (value : Val) (after : Store) : CallRecord :=
  ⟨callPC cmd,Dispatch.name cmd,Dispatch.operands cmd,Dispatch.beforeCall frame cmd,value,after,false⟩

private theorem call_in_range (cmd : Dispatch.Command) : callPC cmd < runnerCode.length := by
  cases cmd <;> simp only [callPC] <;> decide +kernel

private theorem call_name (cmd : Dispatch.Command) : publicName (Dispatch.name cmd) = true := by
  cases cmd <;> rfl

private theorem call_step (cli img : Array String) (analysis : Dispatch.Service) (suffix : World) (fuel : Nat)
    (s before : Store) (cmd : Dispatch.Command)
    (assigned : assignAll (combined cli img analysis suffix) before
      (runnerCode[callPC cmd]'(call_in_range cmd)).body = some (Dispatch.beforeCall s cmd)) :
    publicTrace (combined cli img analysis suffix) (fuel+1) (callPC cmd) before =
      (analysis (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd)).bind
        (fun (value,after) => (publicTrace (combined cli img analysis suffix) fuel 83 (after.set 102 value)).map
          (fun (out,rest) => (out,packetRecord s cmd value after :: rest))) := by
  let w := combined cli img analysis suffix
  let c := runnerCode[callPC cmd]'(call_in_range cmd)
  have location : runnerCode[callPC cmd]? = some c := List.getElem?_eq_getElem (call_in_range cmd)
  have form : ∃ args, c.last = .call ⟨102,[]⟩ (Dispatch.name cmd) args 83 ∧
      args.mapM (Arg.eval w (Dispatch.beforeCall s cmd)) = some (Dispatch.operands cmd) := by
    cases cmd <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨args,terminator,evaluated⟩ := form
  have answered : w.call (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd) =
      analysis (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd) := combined_public (call_name cmd)
  change assignAll w before c.body = _ at assigned
  cases called : analysis (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd) with
  | none =>
    have declined : recordedNext w (callPC cmd) (Dispatch.beforeCall s cmd) c.last = none := by
      rw [terminator]
      simp only [recordedNext,Bind.bind,evaluated,Option.bind_some,answered,called,Option.bind_none]
    have live : c.last ≠ .ret := by rw [terminator]; intro bad; cases bad
    change (runCalls w runnerCode (fuel+1) (callPC cmd) before).map _ = _
    simp only [runCalls,Bind.bind,location,Option.bind_some,assigned,live,ite_false,declined,Option.bind_none,Option.map_none]
  | some pair =>
    rcases pair with ⟨value,after⟩
    have recorded : recordedNext w (callPC cmd) (Dispatch.beforeCall s cmd) c.last =
        some ((83,after.set 102 value),[packetRecord s cmd value after]) := by
      rw [terminator]
      simp only [recordedNext,Bind.bind,evaluated,Option.bind_some,answered,called]
      rfl
    rw [publicTrace_step location assigned recorded]
    simp [w,packetRecord,Function.comp_def,call_name]

theorem dispatch_recorded (cli img : Array String) (analysis : Dispatch.Service) (suffix : World)
    (fuel : Nat) (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    let w := combined cli img analysis suffix
    let s := finalStartup seed cmd json verbose rule
    publicTrace w (fuel+dispatchCost cmd) 67 s =
      (analysis (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd)).bind
        (fun (value,after) => (publicTrace w fuel 83 (after.set 102 value)).map
          (fun (out,rest) => (out,packetRecord s cmd value after :: rest))) := by
  let w := combined cli img analysis suffix
  cases cmd with
  | empty p =>
    let cmd := Dispatch.Command.empty p
    let s := finalStartup seed cmd json verbose rule
    let b := Dispatch.switched s cmd
    let c := (b.set 104 (.ref 1 [17,0,0])).set 105 (.str p)
    change publicTrace w (fuel+3) 67 s = _
    rw [publicTrace_quiet_step (p:=67) (fuel:=fuel+2) rfl (show advance w runnerCode[67] s = some (73,b) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=73) (fuel:=fuel+1) rfl (show advance w runnerCode[73] b = some (74,c) from rfl) rfl]
    exact call_step cli img analysis suffix fuel s c cmd rfl
  | membership p i =>
    let cmd := Dispatch.Command.membership p i
    let s := finalStartup seed cmd json verbose rule
    let b := Dispatch.switched s cmd
    let c := b |>.set 107 (.ref 1 [17,0,0]) |>.set 108 (.ref 1 [17,0,1]) |>.set 109 (.str p)
    let d := c.set 110 (.str i)
    change publicTrace w (fuel+4) 67 s = _
    rw [publicTrace_quiet_step (p:=67) (fuel:=fuel+3) rfl (show advance w runnerCode[67] s = some (72,b) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=72) (fuel:=fuel+2) rfl (show advance w runnerCode[72] b = some (75,c) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=75) (fuel:=fuel+1) rfl (show advance w runnerCode[75] c = some (76,d) from rfl) rfl]
    exact call_step cli img analysis suffix fuel s d cmd rfl
  | overlap l r =>
    let cmd := Dispatch.Command.overlap l r
    let s := finalStartup seed cmd json verbose rule
    let b := Dispatch.switched s cmd
    let c := b |>.set 112 (.ref 1 [17,0,0]) |>.set 113 (.ref 1 [17,0,1]) |>.set 114 (.node "Overlap" []) |>.set 115 (.str l)
    let d := c.set 116 (.str r)
    change publicTrace w (fuel+4) 67 s = _
    rw [publicTrace_quiet_step (p:=67) (fuel:=fuel+3) rfl (show advance w runnerCode[67] s = some (71,b) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=71) (fuel:=fuel+2) rfl (show advance w runnerCode[71] b = some (77,c) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=77) (fuel:=fuel+1) rfl (show advance w runnerCode[77] c = some (78,d) from rfl) rfl]
    exact call_step cli img analysis suffix fuel s d cmd rfl
  | inclusion l r =>
    let cmd := Dispatch.Command.inclusion l r
    let s := finalStartup seed cmd json verbose rule
    let b := Dispatch.switched s cmd
    let c := b |>.set 118 (.ref 1 [17,0,0]) |>.set 119 (.ref 1 [17,0,1]) |>.set 120 (.node "Includes" []) |>.set 121 (.str l)
    let d := c.set 122 (.str r)
    change publicTrace w (fuel+4) 67 s = _
    rw [publicTrace_quiet_step (p:=67) (fuel:=fuel+3) rfl (show advance w runnerCode[67] s = some (70,b) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=70) (fuel:=fuel+2) rfl (show advance w runnerCode[70] b = some (79,c) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=79) (fuel:=fuel+1) rfl (show advance w runnerCode[79] c = some (80,d) from rfl) rfl]
    exact call_step cli img analysis suffix fuel s d cmd rfl
  | equivalence l r =>
    let cmd := Dispatch.Command.equivalence l r
    let s := finalStartup seed cmd json verbose rule
    let b := Dispatch.switched s cmd
    let c := b |>.set 124 (.ref 1 [17,0,0]) |>.set 125 (.ref 1 [17,0,1]) |>.set 126 (.node "Equivalent" []) |>.set 127 (.str l)
    let d := c.set 128 (.str r)
    change publicTrace w (fuel+4) 67 s = _
    rw [publicTrace_quiet_step (p:=67) (fuel:=fuel+3) rfl (show advance w runnerCode[67] s = some (69,b) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=69) (fuel:=fuel+2) rfl (show advance w runnerCode[69] b = some (81,c) from rfl) rfl]
    rw [publicTrace_quiet_step (p:=81) (fuel:=fuel+1) rfl (show advance w runnerCode[81] c = some (82,d) from rfl) rfl]
    exact call_step cli img analysis suffix fuel s d cmd rfl

theorem recorded {cli img} (g : Gates cli img) (analysis : Dispatch.Service) (suffix : Bool → World)
    (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) {out}
    (ran : runDefault cli img analysis suffix seed cmd json verbose rule = some out) :
    ∃ value after, analysis (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) = some (value,after) ∧
      publicTrace (combined cli img analysis (suffix json)) 137 0 (entered seed cmd json verbose rule) =
        some (out,[packetRecord (finalStartup seed cmd json verbose rule) cmd value after]) := by
  rw [runDefault,runScoped_eq g.runner (scope cmd json verbose rule) (prepared g seed)] at ran
  obtain ⟨calls,exactCalls,_⟩ := runCalls_exists ran
  have trace : publicTrace (combined cli img analysis (suffix json)) 137 0 (entered seed cmd json verbose rule) =
      some (out,calls.filter (publicName ∘ CallRecord.name)) := by
    unfold publicTrace
    rw [show entered seed cmd json verbose rule =
      (seed.set promotionOwner backend).set 1 (Dispatch.argument (header json verbose rule) cmd) from rfl,exactCalls]
    rfl
  have start := runTo_extend (startup_extension cli img analysis (suffix json)) (startup_exact g seed cmd json verbose rule)
  obtain ⟨rest,bound,reachedStart⟩ := publicTrace_after_startup start
  have cost : dispatchCost cmd ≤ 4 := by cases cmd <;> simp [dispatchCost]
  let fuel := rest - dispatchCost cmd
  have fuelEq : fuel + dispatchCost cmd = rest := by dsimp [fuel]; omega
  rw [reachedStart,← fuelEq,dispatch_recorded cli img analysis (suffix json) fuel seed cmd json verbose rule] at trace ⊢
  cases called : analysis (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) with
  | none => simp only [called,Option.bind_none] at trace; contradiction
  | some pair =>
    rcases pair with ⟨value,after⟩
    refine ⟨value,after,rfl,?_⟩
    simp only [called,Option.bind_some] at trace ⊢
    cases finished : publicTrace (combined cli img analysis (suffix json)) fuel 83 (after.set 102 value) with
    | none => rw [finished] at trace; contradiction
    | some result =>
      rw [finished] at trace
      rcases result with ⟨t,tail⟩
      have quiet := publicTrace_after_dispatch finished
      subst tail
      simp only [Option.map_some] at trace
      have same : t = out := congrArg Prod.fst (Option.some.inj trace)
      simp only [same,Option.map_some]

namespace Installed

/-- The installed root generates the very same evaluated public record,
including the store immediately after the nested analysis returns. -/
theorem recorded (cfg : ClosedRegistry.Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) {out}
    (ran : (execution cfg cli suffix depth seed cmd json verbose rule).run false = some out) :
    ∃ value after, analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) = some (value,after) ∧
      publicTrace ((install cfg cli suffix depth).machine.eval (depth+1) (.root json)) 137 0
        (entered seed cmd json verbose rule) =
        some (out,[packetRecord (finalStartup seed cmd json verbose rule) cmd value after]) := by
  have reference := (run_exact cfg g suffix depth seed cmd json verbose rule).symm.trans ran
  obtain ⟨value,after,called,traced⟩ := DefaultStartup.recorded g (analysis cfg depth) suffix seed cmd json verbose rule reference
  obtain ⟨⟨result,calls⟩,evaluated,eq⟩ := Option.map_eq_some_iff.mp traced
  have ops := (install cfg cli suffix depth).root_ops (depth+1) json
  have realCalls := ops.replayRecords evaluated (fun call member => by
    have name := runCalls_name_in_code evaluated member
    have exact_ := runCalls_exact evaluated call member
    unfold CallRecord.Exact at exact_ ⊢
    rw [call_eq cfg cli suffix depth json name]
    exact exact_)
  exact ⟨value,after,called,Option.map_eq_some_iff.mpr ⟨(result,calls),realCalls,eq⟩⟩

/-- The selected accessor closes over the caller and receiver produced
by the unique public terminator of the installed run. -/
theorem recorded_owner (cfg : ClosedRegistry.Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) {out}
    (ran : (execution cfg cli suffix depth seed cmd json verbose rule).run false = some out) :
    let start := finalStartup seed cmd json verbose rule
    let caller := Dispatch.beforeCall start cmd
    ∃ value after site frame binding next,
      publicTrace ((install cfg cli suffix depth).machine.eval (depth+1) (.root json)) 137 0
        (entered seed cmd json verbose rule) = some (out,[packetRecord start cmd value after]) ∧
      publicSite (callPC cmd) = some site ∧ runnerCode[callPC cmd]? = some site.code ∧
      OrdinarySelection.pick cfg config (Dispatch.name cmd) (Dispatch.operands cmd) caller =
        some (frame,.core binding next) ∧ binding.caller = caller ∧ binding.operand = caller 97 ∧
      frame.invoke (fun _ => (withAccessor cfg.machine cfg.img).eval depth (.core binding next)) =
        some (value,after) := by
  obtain ⟨value,after,called,traced⟩ := recorded cfg g suffix depth seed cmd json verbose rule ran
  let packet := packetRecord (finalStartup seed cmd json verbose rule) cmd value after
  obtain ⟨⟨result,records⟩,actual,eq⟩ := Option.map_eq_some_iff.mp traced
  have listed : records.filter (publicName ∘ CallRecord.name) = [packet] := congrArg Prod.snd eq
  have member : packet ∈ records := List.mem_of_mem_filter (listed.symm ▸ List.mem_singleton_self packet)
  obtain ⟨⟨frame,ctx⟩,chosen,returned⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨site,binding,next,point,code,context,caller,receiver⟩ :=
    OrdinarySelection.evaluated_owner actual member (call_name cmd) chosen
  subst ctx
  exact ⟨value,after,site,frame,binding,next,traced,point,code,chosen,caller,receiver,returned⟩

end Installed
end RegexRel.OneReader.ForwardCli.DefaultStartup
