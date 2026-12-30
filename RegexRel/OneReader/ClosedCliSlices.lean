import RegexRel.OneReader.ClosedCliPinnedScope

/-! Proof-only composition of the existing checked slices. The executable
entry always uses a single run loop; numeric boundary runners supply
evidence for prefixes of that loop. -/

namespace RegexRel.OneReader.ClosedCli
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

/-- Execute the captured successors up to a continuation block. This
recurrence is the same as MatchWorkerBoundary.runUntil. The CLI's
control-flow proofs can use it without importing the Match worker. -/
def runTo (w : World) (code : List Code) (target : Nat) : Nat → Nat → Store → Option Store
  | 0,pc,s => if pc = target then some s else none
  | fuel+1,pc,s => if pc = target then some s else do
      let c ← code[pc]?
      let (next,t) ← advance w c s
      runTo w code target fuel next t

theorem prefix_of_until {old new : World} {code : List Code} {stop}
    {inv : Nat → Store → Prop}
    (step : ∀ p s c q t, p ≠ stop → inv p s → code[p]? = some c →
      advance old c s = some (q,t) → advance new c s = some (q,t) ∧ inv q t)
    {fuel p s t} (start : inv p s) (ran : runTo old code stop fuel p s = some t) :
    ∃ cost, cost ≤ fuel ∧ Prefix new code cost p s stop t := by
  induction fuel generalizing p s with
  | zero =>
    by_cases here : p = stop
    · subst p
      have same : s = t := by simpa [runTo] using ran
      subst t
      exact ⟨0,Nat.le_refl _,.here _ _⟩
    · simp [runTo,here] at ran
  | succ fuel ih =>
    by_cases here : p = stop
    · subst p
      have same : s = t := by simpa [runTo] using ran
      subst t
      exact ⟨0,Nat.zero_le _,.here _ _⟩
    · simp only [runTo,here,ite_false,Bind.bind] at ran
      obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨q,u⟩,moved,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨update,valid⟩ := step p s c q u here start found moved
      obtain ⟨cost,fits,rest⟩ := ih valid ran
      exact ⟨cost+1,Nat.succ_le_succ fits,.step found update rest⟩

theorem prefix_of_until_ext {old new : World} {code : List Code} {stop fuel p s t}
    (ext : Extension old new) (ran : runTo old code stop fuel p s = some t) :
    ∃ cost, cost ≤ fuel ∧ Prefix new code cost p s stop t :=
  prefix_of_until (inv := fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ moved => ⟨ext.step moved,trivial⟩) trivial ran

theorem dispatch_prefix {old new : World} {s t : Store}
    (switch : advance old runnerCode[67] s = advance new runnerCode[67] s)
    (calls : ∀ n ∈ dispatchCalls, ∀ args s ans,
      old.call n args s = some ans → new.call n args s = some ans)
    (ran : runTo old runnerCode 83 4 67 s = some t) :
    ∃ cost, cost ≤ 4 ∧ Prefix new runnerCode cost 67 s 83 t := by
  let inv := fun p (u : Store) => p ∈ 83 :: dispatchPCs ∧ (p = 67 → u = s)
  apply prefix_of_until (inv:=inv) _ (show inv 67 s from ⟨by decide +kernel,fun _ => rfl⟩) ran
  intro p caller c q out notStop live found moved
  have info := checkedBlock dispatch_static ((List.mem_cons.mp live.1).resolve_left notStop) found
  simp only [dispatchCheck,Bool.and_eq_true] at info
  obtain ⟨⟨⟨⟨body,args⟩,callee⟩,targetsOK⟩,noLoop⟩ := info
  have qTarget := advance_target moved
  have next : inv q out := by
    refine ⟨List.contains_iff_mem.mp (List.all_eq_true.mp targetsOK q qTarget),?_⟩
    intro eq
    subst q
    have loop := List.contains_iff_mem.mpr qTarget
    simp [loop] at noLoop
    exact (noLoop qTarget).elim
  refine ⟨?_,next⟩
  by_cases isSwitch : p = 67
  · subst p
    have state := live.2 rfl
    have block : c = runnerCode[67] := (Option.some.inj found).symm
    subst c
    subst caller
    simpa only [← switch] using moved
  · have different : (p == 67) = false := by simpa using isSwitch
    have plain : c.body.all (plainRhs [] ∘ Prod.snd) = true := by simpa [different] using body
    have noNames : ∀ n ∈ ([] : List String), old.const n = new.const n := by simp
    refine advance_transfer (plainBody_agree noNames plain caller) ?_ ?_ moved
    · intro a member u
      exact plainArg_agree noNames (List.all_eq_true.mp args a member) u
    · intro n member vs u ans returned
      exact calls n (List.contains_iff_mem.mp (List.all_eq_true.mp callee n member)) vs u ans returned

def reportInvariant (p : Nat) (s : Store) : Prop :=
  p ∈ suffixPCs ∧
    ∀ n name, branchWriter p = some (n,name) → ∃ fields, s n = .node "Continue" fields

private theorem discBodies_agree {old new : World} {n body s}
    (same : old.tagNumber "Continue" = new.tagNumber "Continue")
    (disc : discBody n body = true) (known : ∃ fields, s n = .node "Continue" fields) :
    assignAll old s body = assignAll new s body := by
  obtain ⟨fields,saved⟩ := known
  cases body with
  | nil => contradiction
  | cons pair tail =>
    cases tail with
    | cons =>
      rcases pair with ⟨_,rhs⟩
      cases rhs <;> simp [discBody] at disc
    | nil =>
      rcases pair with ⟨dest,rhs⟩
      cases rhs <;> try contradiction
      case disc input =>
        have localRead : input = ⟨n,[]⟩ := of_decide_eq_true disc
        subst input
        have loaded : load s ⟨n,[]⟩ = some (.node "Continue" fields) := by
          simpa [load,locate,sub] using saved
        simp only [assignAll,List.foldlM_cons,List.foldlM_nil,Rhs.eval,loaded,same]

private theorem branch_is_written {parent : World} {c : Code} {q n name s t}
    (where_ : branchWriter q = some (n,name))
    (writer : writesBranch c q = true)
    (reply : ∀ vs u v out, name ∈ branchNames → parent.call name vs u = some (v,out) →
      ∃ fields, v = .node "Continue" fields)
    (taken : advance parent c s = some (q,t)) :
    ∃ fields, t n = .node "Continue" fields := by
  rcases c with ⟨body,last⟩
  simp only [writesBranch,where_] at writer
  cases last <;> try contradiction
  case call dest fn args next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at writer
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,inNames⟩ := writer
    obtain ⟨vs,mid,v,out,called,written⟩ := callWrites taken
    obtain ⟨fields,tag⟩ := reply vs mid v out (List.contains_iff_mem.mp inNames) called
    exact ⟨fields,written.trans tag⟩

private theorem publication_step_of_agreement {old new : World} {p s c q t}
    (constAgree : ∀ name ∈ reportConstants, old.const name = new.const name)
    (tagAgree : old.tagNumber "Continue" = new.tagNumber "Continue")
    (callAgree : ∀ name ∉ startupNames, name ∉ [matchName,emptyName,binaryName] →
      ∀ args caller answer, old.call name args caller = some answer → new.call name args caller = some answer)
    (returnsContinue : ∀ name ∈ branchNames, ∀ args caller value returned,
      old.call name args caller = some (value,returned) → ∃ fields, value = .node "Continue" fields)
    (live : reportInvariant p s) (found : runnerCode[p]? = some c)
    (moved : advance old c s = some (q,t)) :
    advance new c s = some (q,t) ∧ reportInvariant q t := by
  have facts := checkedBlock suffixStatic live.1 found
  simp only [suffixCheck,Bool.and_eq_true] at facts
  obtain ⟨⟨⟨body,args⟩,calls⟩,targetsOK⟩ := facts
  have target := List.all_eq_true.mp targetsOK q (advance_target moved)
  obtain ⟨qInside,writer⟩ := Bool.and_eq_true_iff.mp target
  refine ⟨?_,List.contains_iff_mem.mp qInside,?_⟩
  · have assigned : assignAll old s c.body = assignAll new s c.body := by
      cases h : branchWriter p with
      | none =>
        simp only [readsBranch,h] at body
        exact plainBody_agree constAgree body s
      | some b =>
        rcases b with ⟨n,name⟩
        simp only [readsBranch,h] at body
        exact discBodies_agree tagAgree body (live.2 n name h)
    refine advance_transfer assigned ?_ ?_ moved
    · intro a member state
      exact plainArg_agree constAgree (List.all_eq_true.mp args a member) state
    · intro n member vs state ans returned
      have separated := List.all_eq_true.mp calls n member
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at separated
      exact callAgree n (fun h => Bool.noConfusion
          ((List.contains_iff_mem.mpr h).symm.trans separated.1))
        (fun h => Bool.noConfusion ((List.contains_iff_mem.mpr h).symm.trans separated.2)) vs state ans returned
  · intro n name where_
    exact branch_is_written where_ writer
      (fun args caller value returned accepted answer =>
        returnsContinue name accepted args caller value returned answer) moved

/-- The publication region transfers to the complete runner world when
its library answers and reached Result discriminants agree. -/
theorem publication_prefix_of_agreement {old new : World} {s t : Store}
    (constAgree : ∀ name ∈ reportConstants, old.const name = new.const name)
    (tagAgree : old.tagNumber "Continue" = new.tagNumber "Continue")
    (callAgree : ∀ name ∉ startupNames, name ∉ [matchName,emptyName,binaryName] →
      ∀ args caller answer, old.call name args caller = some answer → new.call name args caller = some answer)
    (returnsContinue : ∀ name ∈ branchNames, ∀ args caller value returned,
      old.call name args caller = some (value,returned) → ∃ fields, value = .node "Continue" fields)
    (ran : runTo old runnerCode 125 24 83 s = some t) :
    ∃ cost, cost ≤ 24 ∧ Prefix new runnerCode cost 83 s 125 t := by
  apply prefix_of_until (inv:=reportInvariant) _ _ ran
  · intro p s c q t _ hs point moved
    exact publication_step_of_agreement constAgree tagAgree callAgree returnsContinue hs point moved
  · refine ⟨by decide +kernel,?_⟩
    intro n name bad
    contradiction

theorem exit_run_of_agreement {old new : World} {s t : Store}
    (callAgree : ∀ name ∈ exitCalls, ∀ args caller answer,
      old.call name args caller = some answer → new.call name args caller = some answer)
    (ran : run old runnerCode 7 125 s = some t) :
    run new runnerCode 7 125 s = some t := by
  have emptyAgreement : ∀ n ∈ ([] : List String), old.const n = new.const n := by simp
  refine run_transfer (inv:=fun p _ => p ∈ exitPCs) ?_ ?_ (by decide +kernel) ran
  · intro p s c q t inside found moved
    have checked := checkedBlock exitStatic inside found
    simp only [exitCheck,Bool.and_eq_true] at checked
    obtain ⟨⟨⟨body,args⟩,calls⟩,targetsOK⟩ := checked
    refine ⟨advance_transfer (plainBody_agree emptyAgreement body s) ?_ ?_ moved,
      List.contains_iff_mem.mp (List.all_eq_true.mp targetsOK q (advance_target moved))⟩
    · intro a member u
      exact plainArg_agree emptyAgreement (List.all_eq_true.mp args a member) u
    · intro name member args caller ans called
      have allowed := List.contains_iff_mem.mp (List.all_eq_true.mp calls name member)
      exact callAgree name allowed args caller ans called
  · intro p s c inside found ret
    have check := checkedBlock exitStatic inside found
    simp only [exitCheck,Bool.and_eq_true] at check
    exact plainBody_agree emptyAgreement check.1.1.1 s


/-- Run the checked ordinary CLI as one 137-block body from bb0. The
premises about startup and dispatch are successful executions of the
captured instructions with bounded fuel. The report path supplies its
own checked rendering interval and policy return. A diagnostic return
uses the same combined world at the reached error boundary. -/
theorem runScoped_ordinary {cli services prepare seed argument json prepared}
    {startup dispatch publish exit : World} {started reached out : Store}
    (gate : runnerBody.check cli = true)
    (scope : mode argument = some json)
    (ready : prepare seed = some prepared)
    (startupAgreement : Extension startup (services json))
    (dispatchSwitch :
      advance dispatch runnerCode[67] started = advance (services json) runnerCode[67] started)
    (dispatchCallsAgree : ∀ name ∈ dispatchCalls, ∀ args caller answer,
      dispatch.call name args caller = some answer → (services json).call name args caller = some answer)
    (startedRun : runTo startup runnerCode 67 27 0 (prepared.set 1 argument) = some started)
    (dispatchedRun : runTo dispatch runnerCode 83 4 67 started = some reached)
    (returned :
      (∃ mid,
        (∀ name ∈ reportConstants, publish.const name = (services json).const name) ∧
        publish.tagNumber "Continue" = (services json).tagNumber "Continue" ∧
        (∀ name ∉ startupNames, name ∉ [matchName,emptyName,binaryName] →
          ∀ args caller answer, publish.call name args caller = some answer →
            (services json).call name args caller = some answer) ∧
        (∀ name ∈ branchNames, ∀ args caller value after,
          publish.call name args caller = some (value,after) → ∃ fields, value = .node "Continue" fields) ∧
        (∀ name ∈ exitCalls, ∀ args caller answer,
          exit.call name args caller = some answer → (services json).call name args caller = some answer) ∧
        runTo publish runnerCode 125 24 83 reached = some mid ∧
        run exit runnerCode 7 125 mid = some out) ∨
      run (services json) runnerCode 7 83 reached = some out) :
    runScoped cli services prepare false 137 seed argument = some out := by
  obtain ⟨startSteps,startBound,startRun⟩ := prefix_of_until_ext startupAgreement startedRun
  obtain ⟨dispatchSteps,dispatchBound,dispatchRun⟩ := dispatch_prefix dispatchSwitch dispatchCallsAgree dispatchedRun
  have entered := startRun.join dispatchRun
  rcases returned with report | diagnostic
  · obtain ⟨mid,constants,tags,calls,branches,exitCalls,published,done⟩ := report
    obtain ⟨reportSteps,reportBound,reportRun⟩ :=
      publication_prefix_of_agreement constants tags calls branches published
    exact runScoped_of_prefix gate scope ready (entered.join reportRun)
      (exit_run_of_agreement exitCalls done) (by omega)
  · exact runScoped_of_prefix gate scope ready entered diagnostic (by omega)

end RegexRel.OneReader.ClosedCli
