import RegexRel.OneReader.ClosedCliSlices
import RegexRel.OneReader.ForwardCliSites

/-! Project the runner's actual call recording to its public dispatch.
Startup and retirement cannot reach an analysis terminator. The checked
public route may therefore prove a single live handoff independently
of the implementation or journal contents of the callees. -/
namespace RegexRel.OneReader.ForwardCli
open ClosedCli ValueMemory
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def publicTrace (w : World) (fuel pc : Nat) (s : Store) : Option (Store × List CallRecord) :=
  (runCalls w runnerCode fuel pc s).map fun (out,calls) => (out,calls.filter (publicName ∘ CallRecord.name))

theorem publicTrace_step {w p q fuel s t u c records}
    (at_ : runnerCode[p]? = some c) (assigned : assignAll w s c.body = some t)
    (recorded : recordedNext w p t c.last = some ((q,u),records)) :
    publicTrace w (fuel+1) p s = (publicTrace w fuel q u).map
      (fun (out,later) => (out,records.filter (publicName ∘ CallRecord.name) ++ later)) := by
  have live : c.last ≠ .ret := by
    intro ret
    simp [ret,recordedNext,End.next] at recorded
  unfold publicTrace
  rw [runCalls]
  simp only [Bind.bind,at_,Option.bind_some,assigned,live,ite_false,recorded]
  cases runCalls w runnerCode fuel q u <;> simp [List.filter_append]

private theorem CallRecord.name_in_endCalls {w p s last result records}
    (recorded : recordedNext w p s last = some (result,records)) {r : CallRecord} (member : r ∈ records) :
    r.name ∈ endCalls last := by
  have site := (recordedNext_site recorded r member).2
  cases last <;> simp_all [endCallSite,endCalls]

theorem publicTrace_quiet_step {w p q fuel s u c}
    (at_ : runnerCode[p]? = some c) (moved : advance w c s = some (q,u))
    (quiet : (endCalls c.last).all (fun n => !publicName n) = true) :
    publicTrace w (fuel+1) p s = publicTrace w fuel q u := by
  obtain ⟨t,assigned,next⟩ := Option.bind_eq_some_iff.mp moved
  have answer := (recordedNext_erased w p t c.last).trans next
  obtain ⟨⟨dest,records⟩,recorded,rfl⟩ := Option.map_eq_some_iff.mp answer
  have empty : records.filter (publicName ∘ CallRecord.name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    have hit := List.all_eq_true.mp quiet r.name (CallRecord.name_in_endCalls recorded member)
    apply Bool.eq_false_iff.mp
    simpa only [Function.comp_apply,Bool.not_eq_true'] using hit
  rw [publicTrace_step at_ assigned recorded,empty]
  cases publicTrace w fuel q u with
  | none => rfl
  | some answer => cases answer; rfl

theorem runTo_extend {old new : World} {code stop fuel p s t}
    (ext : Extension old new) (ran : runTo old code stop fuel p s = some t) :
    runTo new code stop fuel p s = some t := by
  induction fuel generalizing p s with
  | zero => exact ran
  | succ fuel ih =>
    by_cases atStop : p = stop
    · simpa [runTo,atStop] using ran
    · simp only [runTo,atStop,ite_false,Bind.bind] at ran ⊢
      obtain ⟨c,at_,moved⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨q,u⟩,done,next⟩ := Option.bind_eq_some_iff.mp moved
      rw [at_,Option.bind_some,ext.step done,Option.bind_some]
      exact ih next

private def quietBlock (allowed : List Nat) (c : Code) : Bool :=
  (endCalls c.last).all (fun n => !publicName n) && (targets c.last).all allowed.contains

private def startupRegion : List Nat := List.range 67 ++ List.range' 83 54

private theorem startup_quiet : checkBlocks startupRegion (fun _ => quietBlock (67 :: startupRegion)) = true := by
  decide +kernel

private theorem publicTrace_until_startup {w stopFuel p s t}
    (inside : p ∈ 67 :: startupRegion) (ran : runTo w runnerCode 67 stopFuel p s = some t)
    (total : Nat) (bound : stopFuel ≤ total) :
    ∃ rest, stopFuel + rest ≥ total ∧ publicTrace w total p s = publicTrace w rest 67 t := by
  induction stopFuel generalizing p s total with
  | zero =>
    by_cases reached : p = 67
    · have same : s = t := by simpa [runTo,reached] using ran
      exact ⟨total,by omega,by rw [reached,same]⟩
    · simp [runTo,reached] at ran
  | succ fuel ih =>
    by_cases reached : p = 67
    · have same : s = t := by simpa [runTo,reached] using ran
      exact ⟨total,by omega,by rw [reached,same]⟩
    · simp only [runTo,reached,ite_false,Bind.bind] at ran
      obtain ⟨c,known,moved⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨q,u⟩,step,next⟩ := Option.bind_eq_some_iff.mp moved
      have checked := checkedBlock startup_quiet ((List.mem_cons.mp inside).resolve_left reached) known
      obtain ⟨quiet,targetsOk⟩ := Bool.and_eq_true_iff.mp checked
      have stays := List.contains_iff_mem.mp (List.all_eq_true.mp targetsOk q (advance_target step))
      cases total with
      | zero => omega
      | succ total =>
        obtain ⟨rest,lower,more⟩ := ih stays next total (by omega)
        exact ⟨rest,by omega,(publicTrace_quiet_step (fuel:=total) known step quiet).trans more⟩

theorem publicTrace_after_startup {w s t}
    (ran : runTo w runnerCode 67 27 0 s = some t) :
    ∃ rest, 110 ≤ rest ∧ publicTrace w 137 0 s = publicTrace w rest 67 t := by
  have inside : 0 ∈ 67 :: startupRegion := by decide +kernel
  obtain ⟨rest,lower,proved⟩ := publicTrace_until_startup inside ran 137 (by decide)
  exact ⟨rest,by omega,proved⟩

private theorem suffix_quiet {p c} (inside : p ∈ suffixPCs) (at_ : runnerCode[p]? = some c) :
    quietBlock suffixPCs c = true := by
  have check := checkedBlock suffixStatic inside at_
  simp only [suffixCheck,Bool.and_eq_true] at check
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro n hn
    have allowed := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check.1.2 n hn)
    exact allowed.2
  · intro q hq
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check.2 q hq)).1

theorem publicTrace_after_dispatch {w fuel s out calls}
    (ran : publicTrace w fuel 83 s = some (out,calls)) : calls = [] := by
  suffices go : ∀ p, p ∈ suffixPCs → ∀ (s out : Store) (calls : List CallRecord),
    publicTrace w fuel p s = some (out,calls) → calls = [] from go 83 (by decide +kernel) s out calls ran
  clear ran s out calls
  induction fuel with
  | zero => simp [publicTrace,runCalls]
  | succ f ih =>
    intro p inside s out calls ran
    have recorded := Option.map_eq_some_iff.mp ran
    obtain ⟨⟨ret,allCalls⟩,actual,eq⟩ := recorded
    simp only [runCalls,Bind.bind] at actual
    obtain ⟨c,at_,assigned⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨t,assigns,step⟩ := Option.bind_eq_some_iff.mp assigned
    by_cases done : c.last = .ret
    · simp only [done,ite_true] at step
      have empty : [] = allCalls := congrArg Prod.snd (Option.some.inj step)
      subst allCalls
      exact (congrArg Prod.snd eq).symm
    · simp only [done,ite_false] at step
      obtain ⟨⟨⟨q,u⟩,head⟩,after,tail⟩ := Option.bind_eq_some_iff.mp step
      have next : c.last.next w t = some (q,u) := by
        rw [← recordedNext_erased w p t c.last,after]
        rfl
      have moved : advance w c s = some (q,u) := Option.bind_eq_some_iff.mpr ⟨t,assigns,next⟩
      obtain ⟨quiet,stays⟩ := Bool.and_eq_true_iff.mp (suffix_quiet inside at_)
      have qInside := List.contains_iff_mem.mp (List.all_eq_true.mp stays q (advance_target moved))
      rw [publicTrace_quiet_step (fuel:=f) at_ moved quiet] at ran
      exact ih q qInside u out calls ran

end RegexRel.OneReader.ForwardCli
