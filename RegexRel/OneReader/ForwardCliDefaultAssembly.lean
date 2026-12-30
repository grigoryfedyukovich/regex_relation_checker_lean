import RegexRel.OneReader.ForwardCliDefaultStartup

/-! The default Forward startup and public dispatch run in one checked
runner world. Installing output operations does not change any reached
startup instruction or public operand. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup
open ClosedCli
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def combined (cli img : Array String) (analysis : Dispatch.Service) (suffix : World) : World where
  tagNumber := tags
  const n := ((world cli img).const n).orElse fun _ => suffix.const n
  call n args s := ((world cli img).call n args s).orElse fun _ =>
    if dispatchCalls.contains n then (Dispatch.world analysis).call n args s else suffix.call n args s

private theorem constructor_names : (backends.map constructorName).all startupNames.contains = true := by
  decide +kernel

private theorem startup_name {cli img n args s ans} (called : (world cli img).call n args s = some ans) :
    n ∈ startupNames := by
  simp only [world] at called
  split at called
  all_goals first
    | exact (by decide +kernel)
    | contradiction
    | (split at called
       · rename_i accepted
         have both := Bool.and_eq_true_iff.mp accepted
         rw [beq_iff_eq.mp both.2]
         exact List.contains_iff_mem.mp (List.all_eq_true.mp constructor_names _
           (List.mem_map_of_mem (List.contains_iff_mem.mp both.1)))
       · contradiction)

private theorem dispatch_disjoint : dispatchCalls.all (fun n => !startupNames.contains n) = true := by
  decide +kernel

theorem startup_refuses {cli img n args s} (absent : n ∉ startupNames) :
    (world cli img).call n args s = none := by
  cases called : (world cli img).call n args s with
  | none => rfl
  | some answer => exact (absent (startup_name called)).elim

private theorem startup_refuses_dispatch {cli img n args s} (h : n ∈ dispatchCalls) :
    (world cli img).call n args s = none :=
  startup_refuses (fun mem => Bool.noConfusion
    ((List.contains_iff_mem.mpr mem).symm.trans (by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp dispatch_disjoint n h)))

theorem startup_extension (cli img : Array String) (analysis : Dispatch.Service) (suffix : World) :
    Extension (world cli img) (combined cli img analysis suffix) where
  tags := rfl
  constants _ _ ran := by simp [combined,ran]
  calls _ _ _ _ ran := by simp [combined,ran]

theorem dispatch_agrees {cli img : Array String} {analysis : Dispatch.Service} {suffix : World}
    {name args caller value} (inDispatch : name ∈ dispatchCalls)
    (ran : (Dispatch.world analysis).call name args caller = some value) :
    (combined cli img analysis suffix).call name args caller = some value := by
  simp [combined,startup_refuses_dispatch inDispatch,inDispatch,ran]

theorem combined_public {cli img : Array String} {analysis : Dispatch.Service} {suffix : World}
    {name args caller} (isPublic : publicName name = true) :
    (combined cli img analysis suffix).call name args caller = analysis name args caller := by
  have listed := List.contains_iff_mem.mp isPublic
  have inDispatch : name ∈ dispatchCalls := by
    simp only [publicName,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with h | h | h <;> simp [h,dispatchCalls]
  simp [combined,startup_refuses_dispatch inDispatch,inDispatch,Dispatch.world,isPublic]

theorem scope (cmd : Dispatch.Command) (j v : Bool) (rule : Val) :
    mode (Dispatch.argument (header j v rule) cmd) = some j := by
  cases cmd <;> rfl

private theorem command_switch (cli img : Array String) (analysis : Dispatch.Service) (suffix : World)
    (seed : Store) (cmd : Dispatch.Command) (j v : Bool) (rule : Val) :
    let s := finalStartup seed cmd j v rule
    advance (Dispatch.world analysis) runnerCode[67] s = advance (combined cli img analysis suffix) runnerCode[67] s := by
  cases cmd <;> rfl

private theorem dispatch_frame (seed : Store) (cmd : Dispatch.Command) (j v : Bool) (rule : Val) :
    let s := finalStartup seed cmd j v rule
    Dispatch.entered s (header j v rule) cmd config "OrientedBackend" [inner,forward,Cell.cell .free (Cell.selection none)] = s := by
  dsimp only
  let s := finalStartup seed cmd j v rule
  obtain ⟨one,two,loan,recv,_⟩ := native_frame seed cmd j v rule
  funext k
  by_cases oneK : k = 1
  · subst k
    exact one.symm
  by_cases twoK : k = 2
  · subst k
    exact two.symm
  by_cases loanK : k = 47
  · subst k
    exact loan.symm
  by_cases recvK : k = 94
  · subst k
    exact recv.symm
  simp [Dispatch.entered,Store.set,oneK,twoK,loanK,recvK]

theorem dispatch_exact (analysis : Dispatch.Service) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) :
    let s := finalStartup seed cmd json verbose rule
    runTo (Dispatch.world analysis) runnerCode 83 4 67 s =
      (analysis (Dispatch.name cmd) (Dispatch.operands cmd) (Dispatch.beforeCall s cmd)).map
        (fun (value,returned) => returned.set 102 value) := by
  let s := finalStartup seed cmd json verbose rule
  have ran := Dispatch.exact analysis s (header json verbose rule) cmd config "OrientedBackend"
    [inner,forward,Cell.cell .free (Cell.selection none)]
  dsimp only at ran
  rw [dispatch_frame seed cmd json verbose rule] at ran
  exact ran

def runDefault (cli img : Array String) (analysis : Dispatch.Service) (suffix : Bool → World)
    (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) : Option Store :=
  runScoped cli (fun j => combined cli img analysis (suffix j)) (prepare cli) false 137 seed
    (Dispatch.argument (header json verbose rule) cmd)

/-- No startup, dispatch, or service transfer assumption is needed. The
suffix continues in the same world and the actual returned caller store. -/
theorem runDefault_suffix {cli img} (g : Gates cli img) (analysis : Dispatch.Service)
    (suffix : Bool → World) (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val)
    {value after} (reply : analysis (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) = some (value,after)) :
    ∃ fuel, 106 ≤ fuel ∧ runDefault cli img analysis suffix seed cmd json verbose rule =
      run (combined cli img analysis (suffix json)) runnerCode fuel 83 (after.set 102 value) := by
  have started := startup_exact g seed cmd json verbose rule
  obtain ⟨n,bound,first⟩ := prefix_of_until_ext (startup_extension cli img analysis (suffix json)) started
  have dispatched : runTo (Dispatch.world analysis) runnerCode 83 4 67 (finalStartup seed cmd json verbose rule) =
      some (after.set 102 value) := by
    rw [dispatch_exact analysis seed cmd json verbose rule,reply]
    rfl
  obtain ⟨m,fits,second⟩ := ClosedCli.dispatch_prefix
    (command_switch cli img analysis (suffix json) seed cmd json verbose rule)
    (fun _ named _ _ _ exactCall => dispatch_agrees named exactCall) dispatched
  have prefixRun := first.join second
  let remaining := 137 - (m+n)
  have enough : remaining + (m+n) = 137 := by dsimp [remaining]; omega
  refine ⟨remaining,by dsimp [remaining]; omega,?_⟩
  rw [runDefault,runScoped_eq g.runner (scope cmd json verbose rule) (prepared g seed),← enough]
  exact prefixRun.splice remaining

end RegexRel.OneReader.ForwardCli.DefaultStartup
