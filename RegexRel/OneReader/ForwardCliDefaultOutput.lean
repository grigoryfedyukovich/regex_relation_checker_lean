import RegexRel.OneReader.ForwardCliDefaultDiagnostic
import RegexRel.OneReader.RelationCliJsonWorld
import RegexRel.OneReader.ClosedCliLegacy

/-! A single default CLI service supports both successful JSON publication
and the input-error return. The service retains the checked JSON patching,
policy and diagnostic implementations. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Output
open ClosedCli
open RelationCli (runnerBody runnerCode)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

abbrev Services := RelationCliJson.Services

def suffix (cli img : Array String) (json : Services) : World where
  tagNumber := tags
  const n := ((RelationCliJson.world cli img json).const n).orElse fun _ => (Diagnostic.suffix cli).const n
  call n args s := ((RelationCliJson.world cli img json).call n args s).orElse fun _ =>
    (Diagnostic.suffix cli).call n args s

def services (cli img : Array String) (json : Services) : Bool → World
  | true => suffix cli img json
  | false => Diagnostic.suffix cli

private theorem json_constants (cli img : Array String) (json : Services) (analysis : Dispatch.Service)
    {n : String} (used : n ∈ reportConstants) :
    (RelationCliJson.world cli img json).const n = (combined cli img analysis (suffix cli img json)).const n := by
  simp only [reportConstants,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> rfl

private theorem json_calls {cli img json analysis n args s ans} (afterStartup : n ∉ startupNames)
    (outside : n ∉ [matchName,emptyName,binaryName])
    (called : (RelationCliJson.world cli img json).call n args s = some ans) :
    (combined cli img analysis (suffix cli img json)).call n args s = some ans := by
  by_cases deref : n = derefName
  · subst n
    change none = some ans at called
    contradiction
  have disjoint : n ∉ dispatchCalls := by
    intro here
    simp only [dispatchCalls,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with h | h | h | h
    · exact outside (by simp [h])
    · exact outside (by simp [h])
    · exact outside (by simp [h])
    · exact deref h
  simp [combined,startup_refuses afterStartup,disjoint,suffix,called]

private theorem json_branches {cli img json n args s value after} (name : n ∈ branchNames)
    (called : (RelationCliJson.world cli img json).call n args s = some (value,after)) :
    ∃ fields, value = .node "Continue" fields := by
  simp only [branchNames,List.mem_cons,List.not_mem_nil,or_false] at name
  rcases name with rfl | rfl | rfl
  all_goals
    simp only [RelationCliJson.world,reportBranchName,stringBranchName,unitBranchName] at called
    split at called
    all_goals first
      | (exfalso
         rename_i different
         exact (of_decide_eq_false rfl) different)
      | (change none = some (value,after) at called; contradiction)
      | exact ⟨_,congrArg Prod.fst (Option.some.inj called).symm⟩

private theorem exit_calls {cli img json analysis n args s ans} (used : n ∈ exitCalls)
    (called : (RelationCliExit.world cli img).call n args s = some ans) :
    (combined cli img analysis (suffix cli img json)).call n args s = some ans := by
  simp only [exitCalls,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;>
    exact json_calls (by decide +kernel) (by decide +kernel) called

/-- Join checked publication and native exit on their common store.
The runner's service agreement follows from the installed definitions. -/
theorem run_published {cli img} (g : Gates cli img) (json : Services) (analysis : Dispatch.Service)
    (seed : Store) (command : Dispatch.Command) (verbose : Bool) (rule : Val)
    {report : Val} {after mid out : Store}
    (reply : analysis (Dispatch.name command) (Dispatch.operands command)
      (Dispatch.beforeCall (finalStartup seed command true verbose rule) command) =
      some (RelationCliJson.ok report,after))
    (printed : RelationCliJson.render cli img json (after.set 102 (RelationCliJson.ok report)) = some mid)
    (returned : RelationCliExit.exit cli img mid = some out) :
    runDefault cli img analysis (services cli img json) seed command true verbose rule = some out := by
  obtain ⟨fuel,bound,started⟩ := runDefault_suffix g analysis (services cli img json) seed command true verbose rule reply
  have rendered : runTo (RelationCliJson.world cli img json) runnerCode 125 24 83
      (after.set 102 (RelationCliJson.ok report)) = some mid := by
    rw [runTo_eq_runUntil]
    simp only [RelationCliJson.render,guard,g.runner,ite_true,ReportHelpers.CheckedBody.compiled g.runner,
      Bind.bind,Option.bind_some] at printed
    exact printed
  have exited : run (RelationCliExit.world cli img) runnerCode 7 125 mid = some out := by
    simp only [RelationCliExit.exit,guard,g.runner,ite_true,ReportHelpers.CheckedBody.compiled g.runner,
      Bind.bind,Option.bind_some] at returned
    exact returned
  obtain ⟨cost,fits,publication⟩ := publication_prefix_of_agreement
    (fun _ h => json_constants cli img json analysis h) rfl
    (fun _ a b _ _ _ called => json_calls a b called)
    (fun _ h _ _ _ _ called => json_branches h called) rendered
  rw [started]
  exact publication.spliceWithin (exit_run_of_agreement (fun _ h _ _ _ called => exit_calls h called) exited) (by omega)

private theorem diagnostic_extension {cli img json} :
    Extension (Diagnostic.suffix cli) (suffix cli img json) where
  tags := rfl
  constants n _ found := by
    by_cases name : n = "render_analysis_error"
    · subst n
      exact found
    · simp [Diagnostic.suffix,name] at found
  calls n args s ans found := by
    simp only [Diagnostic.suffix] at found
    split at found
    all_goals first
      | contradiction
      | (change (Option.none : Option (Val × Store)).orElse (fun _ => _) = some ans
         exact found)

private theorem combined_diagnostic_extension (cli img : Array String) (analysis : Dispatch.Service)
    (json : Services) : Extension (combined cli img analysis (Diagnostic.suffix cli))
      (combined cli img analysis (suffix cli img json)) where
  tags := rfl
  constants n v found := by
    simp only [combined] at found ⊢
    cases base : (world cli img).const n with
    | some _ => simpa only [base,Option.orElse_some] using found
    | none =>
      simp only [base,Option.orElse_none] at found ⊢
      exact diagnostic_extension.constants n v found
  calls n args s ans found := by
    simp only [combined] at found ⊢
    cases base : (world cli img).call n args s with
    | some _ => simpa only [base,Option.orElse_some] using found
    | none =>
      cases site : dispatchCalls.contains n with
      | true => simpa only [base,Option.orElse_none,site,ite_true] using found
      | false =>
        simp only [base,Option.orElse_none,site,Bool.false_eq_true,ite_false] at found ⊢
        exact diagnostic_extension.calls n args s ans found

private theorem run_extension {old new : World} (extends_ : Extension old new)
    {code p fuel s out} (ran : run old code fuel p s = some out) :
    run new code fuel p s = some out := by
  induction fuel generalizing p s with
  | zero => contradiction
  | succ fuel ih =>
    simp only [run,Bind.bind] at ran ⊢
    obtain ⟨c,found,used⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,wrote,last⟩ := Option.bind_eq_some_iff.mp used
    rw [found,Option.bind_some,extends_.assigns wrote,Option.bind_some]
    split at last
    · rename_i done
      simp only [done,ite_true]
      exact last
    · rename_i live
      obtain ⟨⟨next,t⟩,moved,rest⟩ := Option.bind_eq_some_iff.mp last
      simp only [live,ite_false]
      rw [extends_.next moved,Option.bind_some]
      exact ih rest

theorem run_diagnostic {cli img} (g : Gates cli img) (diagnostic : RelationCliDiagnostic.check cli = true)
    (json : Services) (analysis : Dispatch.Service) (seed : Store) (command : Dispatch.Command)
    (j verbose : Bool) (rule : Val) (error : FrontendError) {after : Store}
    (reply : analysis (Dispatch.name command) (Dispatch.operands command)
      (Dispatch.beforeCall (finalStartup seed command j verbose rule) command) =
      some (Diagnostic.inputError error,after)) :
    runDefault cli img analysis (services cli img json) seed command j verbose rule =
      some (Diagnostic.finalError (after.set 102 (Diagnostic.inputError error)) error) := by
  obtain ⟨fuel,bound,started⟩ := runDefault_suffix g analysis (services cli img json) seed command j verbose rule reply
  have tail := Diagnostic.suffix_exact (img := img) analysis diagnostic
    (after.set 102 (Diagnostic.inputError error)) error rfl
  rw [started,show fuel = 7+(fuel-7) by omega]
  refine run_more ?_ (fuel-7)
  cases j
  · exact tail
  · exact run_extension (combined_diagnostic_extension cli img analysis json) tail

end RegexRel.OneReader.ForwardCli.DefaultStartup.Output
