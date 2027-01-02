import RegexRel.OneReader.ForwardCliDefaultInstallation

/-! The public analysis frame can update its four returned journals.
It retains the live command flags, configuration, and owner used by
the remaining CLI instructions. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedRegistry (relationPass)
open OrdinarySelection (callerReturn)
open ValueMemory (Frame)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem analysis_keeps {cfg depth n args caller value after k}
    (reply : analysis cfg depth n args caller = some (value,after))
    (outside : k ∉ [990,991,992,993]) : after k = caller k := by
  obtain ⟨⟨f,c⟩,chosen,replied⟩ := Option.bind_eq_some_iff.mp reply
  simp only [OrdinarySelection.pick,Bind.bind,Option.bind_eq_some_iff] at chosen
  obtain ⟨⟨command,operand⟩,_,_,_,_,_,_,_,picked⟩ := chosen
  cases Option.some.inj picked
  obtain ⟨finished,_,returned⟩ := Option.bind_eq_some_iff.mp replied
  change some (finished 0, callerReturn caller finished command) = some (value,after) at returned
  have same : callerReturn caller finished command = after := congrArg Prod.snd (Option.some.inj returned)
  rw [← same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  cases command <;> simp [callerReturn,relationPass,Store.set,outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]

theorem before_call_control (seed : Store) (command : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    let s := Dispatch.beforeCall (finalStartup seed command json verbose rule) command
    sub (s 1) [6] = some (.bool json) ∧ sub (s 1) [9] = some rule ∧
    sub (s 2) [5] = some (.int 10) ∧ s 94 = owner := by
  cases command <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem returned_control {cfg depth seed command json verbose rule value after}
    (reply : analysis cfg depth (Dispatch.name command) (Dispatch.operands command)
      (Dispatch.beforeCall (finalStartup seed command json verbose rule) command) = some (value,after)) :
    let s := after.set 102 value
    sub (s 1) [6] = some (.bool json) ∧ sub (s 1) [9] = some rule ∧
    sub (s 2) [5] = some (.int 10) ∧ s 94 = owner := by
  have one := analysis_keeps (k := 1) reply (by decide)
  have two := analysis_keeps (k := 2) reply (by decide)
  have recv := analysis_keeps (k := 94) reply (by decide)
  simpa only [Store.set,show (1 = 102) = False by decide,
    show (2 = 102) = False by decide,show (94 = 102) = False by decide,
    ite_false,one,two,recv] using before_call_control seed command json verbose rule

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
