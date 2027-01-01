import RegexRel.OneReader.MatchFrontendPrefix

namespace RegexRel.OneReader.MatchSizeBuilderCalls
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Unpack an actually followed block. The guard on the successor cannot
be discharged with a plausible but unexecuted branch. -/
theorem follow_head {w : World} {code : List Code} {p q : Nat} {rest : List Nat}
    {s t : Store} (ran : follow w code (p::q::rest) s = some t) :
    ∃ c u, code[p]? = some c ∧ advance w c s = some (q,u) ∧
      follow w code (q::rest) u = some t := by
  rw [follow] at ran
  cases hc : code[p]? with
  | none => simp [hc,bind,Option.bind] at ran
  | some c =>
    cases ha : advance w c s with
    | none => simp [hc,ha,bind,Option.bind] at ran
    | some step =>
      obtain ⟨next,u⟩ := step
      by_cases h : next = q
      · subst next
        refine ⟨c,u,rfl,ha,?_⟩
        simpa [hc,ha,bind,Option.bind,guard] using ran
      · simp [hc,ha,bind,Option.bind,guard,h] at ran

theorem advance_live {w : World} {c : Code} {p : Nat} {s t : Store}
    (step : advance w c s = some (p,t)) : c.last ≠ .ret := by
  intro ret
  simp [advance,ret,End.next] at step

/-- The native block-fuel runner executes precisely the same transition
as the checked path. There is no branch oracle or path parameter in run. -/
theorem run_advance {w : World} {g : List Code} {c : Code} {p q : Nat} {s t : Store}
    (found : g[p]? = some c) (step : advance w c s = some (q,t)) (fuel : Nat) :
    run w g (fuel+1) p s = run w g fuel q t := by
  have live := advance_live step
  simp only [advance,Option.bind_eq_some_iff] at step
  obtain ⟨m,body,moved⟩ := step
  simp [run,found,body,live,moved]

/-- If an admitted path reaches the exact boundary store, the full runner
with that many additional blocks of fuel resumes at precisely that store.
The prefix's PCs are checked witnesses, not input to the full runner. -/
theorem run_resume {w : World} {g : List Code} (rest : List Nat) (p q fuel : Nat)
    {s t : Store} (followed : follow w g (p::rest ++ [q]) s = some t) :
    run w g (rest.length+1+fuel) p s = run w g fuel q t := by
  induction rest generalizing p s with
  | nil =>
    have h : follow w g [p,q] s = some t := by simpa using followed
    obtain ⟨c,u,found,moved,done⟩ := follow_head h
    rw [follow_last] at done
    cases Option.some.inj done
    simpa [Nat.add_comm] using run_advance found moved fuel
  | cons r rs ih =>
    have h : follow w g (p::r::(rs++[q])) s = some t := by simpa using followed
    obtain ⟨c,u,found,moved,following⟩ := follow_head h
    have later := ih r following
    have eq : (r::rs).length+1+fuel = (rs.length+1+fuel)+1 := by simp; omega
    rw [eq,run_advance found moved,later]

theorem returns_after_path {w : World} {g : List Code} {p q : Nat} {s t : Store}
    {P : Store → Prop} (rest : List Nat)
    (followed : follow w g (p::rest ++ [q]) s = some t)
    (suffix : Returns w g q t P) :
    Returns w g p s P := by
  obtain ⟨n,u,post,done⟩ := suffix
  refine ⟨rest.length+1+n,u,post,fun k => ?_⟩
  rw [show rest.length+1+n+k = rest.length+1+(n+k) by omega]
  rw [run_resume rest p q (n+k) followed,done]

end RegexRel.OneReader.MatchSizeBuilderCalls
