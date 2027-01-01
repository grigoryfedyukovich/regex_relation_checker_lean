import RegexRel.OneReader.ClosedAgreement
import RegexRel.OneReader.RelationDispatchPublic

/-! Ordinary queries take bb0 → bb2 → bb3 → bb9. No later edge
can go back into the wrong-query formatter, whatever the services do. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RelationDispatch RelationValidatorCaller
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000

def tailEnd (limit : Nat) : End → Bool
  | .goto n | .check _ _ n | .drop _ n => decide (limit ≤ n)
  | .ret | .stop => true
  | .call _ _ _ n => decide (limit ≤ n)
  | .switch _ arms other =>
    arms.all (fun a => decide (limit ≤ a.2)) && other.toList.all (fun k => decide (limit ≤ k))

private theorem drop_target {s d n pair k t} (h : finishDrop s d n pair = some (k,t)) : k = n := by
  unfold finishDrop at h
  split at h
  · simp only [Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨r,p⟩,_,_,_,eq⟩ := h
    exact (congrArg Prod.fst (Option.some.inj eq)).symm
  · contradiction

theorem tail_target {limit last w s k t} (gt : tailEnd limit last = true)
    (moved : End.next w s last = some (k,t)) : limit ≤ k := by
  cases last with
  | ret | stop => contradiction
  | goto n =>
    have e : n = k := congrArg Prod.fst (Option.some.inj moved)
    exact e ▸ of_decide_eq_true gt
  | check a b n =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at moved
    obtain ⟨v,_,h⟩ := moved
    split at h
    · cases Option.some.inj h
      exact of_decide_eq_true gt
    · contradiction
  | drop d n =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at moved
    obtain ⟨args,_,ans,_,ok⟩ := moved
    rw [drop_target ok]
    exact of_decide_eq_true gt
  | call d name args n =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at moved
    obtain ⟨vs,_,⟨v,z⟩,_,u,_,ok⟩ := moved
    cases Option.some.inj ok
    exact of_decide_eq_true gt
  | switch a arms other =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at moved
    obtain ⟨i,_,ok⟩ := moved
    obtain ⟨targets,defaultTarget⟩ := Bool.and_eq_true_iff.mp gt
    split at ok
    · rename_i pair found
      cases Option.some.inj ok
      exact of_decide_eq_true (List.all_eq_true.mp targets _ (List.mem_of_find?_eq_some found))
    · obtain ⟨n,found,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact of_decide_eq_true (List.all_eq_true.mp defaultTarget k (by simp [found]))

def safeTail (limit : Nat) (g : List Code) :=
  (List.range g.length).all fun pc =>
    if pc < limit then true else
    match g[pc]? with
    | none => false
    | some b => tailEnd limit b.last && match endCallSite b.last with
      | none => true
      | some (name,_) => relationCoreFirst name || relationCoreE3 name

theorem binary_safe : safeTail 9 binaryCode = true := by decide
theorem empty_safe : safeTail 0 emptyCode = true := by decide

theorem tail_calls {g limit pc w fuel s out cs} (safe : safeTail limit g = true)
    (after : limit ≤ pc) (ran : runCalls w g fuel pc s = some (out,cs)) :
    ∀ r ∈ cs, (relationCoreFirst r.name || relationCoreE3 r.name) = true := by
  induction fuel generalizing pc s cs with
  | zero => contradiction
  | succ fuel ih =>
    simp only [runCalls,Bind.bind] at ran
    obtain ⟨block,found,rest⟩ := Option.bind_eq_some_iff.mp ran
    have bounded : pc < g.length := by
      by_contra no
      rw [List.getElem?_eq_none (Nat.le_of_not_gt no)] at found
      contradiction
    have here := List.all_eq_true.mp safe pc (List.mem_range.mpr bounded)
    simp only [Nat.not_lt.mpr after,↓reduceIte,found,Bool.and_eq_true] at here
    obtain ⟨u,_,continued⟩ := Option.bind_eq_some_iff.mp rest
    by_cases done : block.last = .ret
    · simp [done] at continued
      rw [continued.2]
      simp
    simp only [done,↓reduceIte] at continued
    obtain ⟨⟨⟨dest,z⟩,calls⟩,moved,more⟩ := Option.bind_eq_some_iff.mp continued
    obtain ⟨⟨result,tail⟩,returned,eq⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ : result = out ∧ calls ++ tail = cs := Prod.mk.inj (Option.some.inj eq)
    intro r member
    rcases List.mem_append.mp member with first|later
    · have accepted := here.2
      rw [(recordedNext_site moved _ first).2] at accepted
      exact accepted
    · have step := recordedNext_erased w pc u block.last
      rw [moved] at step
      exact ih (tail_target here.1 step.symm) returned _ later


private theorem advance_calls {w : World} {g : List Code} {pc : Nat} {s fuel out cs} {b : Code} {k : Nat} {t : Store}
    (atpc : g[pc]? = some b) (silent : endCallSite b.last = none)
    (step : advance w b s = some (k,t))
    (ran : runCalls w g (fuel+1) pc s = some (out,cs)) :
    runCalls w g fuel k t = some (out,cs) := by
  simp only [runCalls,Bind.bind,atpc,Option.bind_some] at ran
  obtain ⟨u,assigned,rest⟩ := Option.bind_eq_some_iff.mp ran
  simp only [advance,assigned,Option.bind_some] at step
  by_cases done : b.last = .ret
  · rw [done] at step
    contradiction
  simp only [done,↓reduceIte] at rest
  obtain ⟨⟨⟨dest,z⟩,calls⟩,moved,more⟩ := Option.bind_eq_some_iff.mp rest
  have eq := recordedNext_erased w pc u b.last
  rw [moved,step] at eq
  have pair : (dest,z) = (k,t) := Option.some.inj eq
  cases pair
  have nil : calls = [] := by
    cases calls with
    | nil => rfl
    | cons head tail =>
      have bad := (recordedNext_site moved head (List.mem_cons_self ..)).2
      rw [silent] at bad
      contradiction
  obtain ⟨⟨v,tail⟩,res,e⟩ := Option.bind_eq_some_iff.mp more
  subst calls
  rw [res]
  exact e

set_option linter.unusedSimpArgs false in
theorem binary_calls {w : World} (tags : w.tagNumber = RelationFrontend.tagNumber)
    (s : Store) (q l r : String) (cfg : Val)
    (kind : q = "Overlap" ∨ q = "Includes" ∨ q = "Equivalent")
    {fuel out cs} (ran : runCalls w binaryCode fuel 0
      (binaryCoreInitial s (.node q []) (.str l) (.str r) cfg) = some (out,cs)) :
    ∀ r ∈ cs, (relationCoreFirst r.name || relationCoreE3 r.name) = true := by
  let init := binaryCoreInitial s (.node q []) (.str l) (.str r) cfg
  let started := init.set 7 (.nat (RelationFrontend.tagNumber q))
  let good := started.set 6 (.bool true)
  have h0 : advance w binaryCode[0] init = some (2,started) := by
    rcases kind with rfl|rfl|rfl <;>
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
        binaryCode,init,started,binaryCoreInitial,binaryEntered,binaryEntryFrame,binaryRawInitial,
        tags,RelationFrontend.tagNumber,Store.set]
  have h2 : advance w binaryCode[2] started = some (3,good) := rfl
  have h3 : advance w binaryCode[3] good = some (9,good) := rfl
  cases fuel with
  | zero => contradiction
  | succ n =>
    have r0 := advance_calls (b := binaryCode[0]) rfl rfl h0 ran
    cases n with
    | zero => contradiction
    | succ m =>
      have r2 := advance_calls (b := binaryCode[2]) rfl rfl h2 r0
      cases m with
      | zero => contradiction
      | succ a =>
        have r3 := advance_calls (b := binaryCode[3]) rfl rfl h3 r2
        exact tail_calls binary_safe (Nat.le_refl _) r3

end RegexRel.OneReader.ClosedRegistry
