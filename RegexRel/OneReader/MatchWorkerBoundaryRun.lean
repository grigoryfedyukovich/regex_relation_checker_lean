import RegexRel.OneReader.MatchCheckedEntry
import RegexRel.OneReader.Journal

namespace RegexRel.OneReader.MatchWorkerBoundary
open SourceMatch.Trust.LiveBuild (Plan)
open MatchSizeBuilderCalls MatchCheckedEntry MatchRoute
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-- Follow actual successor PCs, stopping before executing the selected
boundary block. This is a numeric-fuel runner, not a supplied path or
branch oracle. A wrong branch that returns or gets stuck never arrives. -/
def runUntil (w : World) (code : List Code) (target : Nat) : Nat → Nat → Store → Option Store
  | 0,pc,s => if pc = target then some s else none
  | fuel+1,pc,s => if pc = target then some s else do
      let c ← code[pc]?
      let (next,t) ← advance w c s
      runUntil w code target fuel next t

/-- A checked path is evidence for (not an input to) the ordinary
numeric-fuel prefix runner. No earlier PC may equal the stop boundary. -/
theorem runUntil_follow {w : World} {code : List Code} {target p : Nat} {s t : Store}
    (rest : List Nat) (extra : Nat) (unique : target ∉ p::rest)
    (reached : follow w code (p::rest ++ [target]) s = some t) :
    runUntil w code target (rest.length+1+extra) p s = some t := by
  induction rest generalizing p s with
  | nil =>
    have first : p ≠ target := fun h => unique (by simp [h])
    have path : follow w code [p,target] s = some t := by simpa using reached
    obtain ⟨c,u,found,moved,done⟩ := follow_head path
    rw [follow_last] at done
    cases Option.some.inj done
    rw [show ([] : List Nat).length+1+extra = extra+1 by simp [Nat.add_comm]]
    cases extra <;> simp [runUntil,first,found,moved]
  | cons q qs ih =>
    have first : p ≠ target := fun h => unique (by simp [h])
    have more : target ∉ q::qs := fun h => unique (List.mem_cons_of_mem _ h)
    have path : follow w code (p::q::(qs++[target])) s = some t := by simpa using reached
    obtain ⟨c,u,found,moved,done⟩ := follow_head path
    rw [show (q::qs).length+1+extra = (qs.length+1+extra)+1 by simp; omega]
    simp only [runUntil,first,ite_false,Bind.bind,found,Option.bind_some,moved]
    exact ih more done

/-- Compile the checked real body, run its actual prefix, and call the
suspended continuation only at the reached boundary. -/
def corePlan {C : Type} (w : World) (img : Array String) (target prefixFuel : Nat)
    (resume : Store → Plan C Store) (s : Store) : Plan C Store :=
  if MatchRoute.check img then
    match compile MatchRoute.coreText with
    | none => .done none
    | some code =>
      match runUntil w code target prefixFuel 0 s with
      | some t => resume t
      | none => .done none
  else .done none

/-- The actual canonical path is used only in the proof of the numeric
prefix. The executable receives no parsed tree, graph, or target store. -/
theorem corePlan_reached {C : Type} {w : World} {img : Array String} {s t : Store}
    (gate : MatchRoute.check img = true) (resume : Store → Plan C Store)
    (reached : follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22] s = some t) (extra : Nat) :
    corePlan w img 22 (11+extra) resume s = resume t := by
  have checks := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at checks
  have arrived : runUntil w MatchRoute.coreCode 22 (11+extra) 0 s = some t :=
    runUntil_follow (target:=22) (p:=0) [1,2,5,12,13,15,17,18,19,21] extra (by decide) reached
  simp only [corePlan,gate,ite_true,checks.2.1,arrived]

/-- The real outer entry call is suspended around the checked core. No
predicted core result is supplied to the callback, and credit denial
prevents the outer entry from receiving a returned value. -/
def entryService {C : Type} (w : World) (img : Array String) (target prefixFuel : Nat)
    (resume : Store → Plan C Store) : Journal.Service C :=
  fun name args s =>
    match name,args with
    | "analyze_match_with_backend",[pat,input,.ref 70 [],backend] =>
      (corePlan w img target prefixFuel resume (MatchRoute.initial s pat input (s 70) backend)).mapValue
        (fun inner => (inner 0,MatchCheckedEntry.passBack s inner))
    | _,_ => .done none

def publicPlan {C : Type} (w : World) (img : Array String) (target prefixFuel : Nat)
    (resume : Store → Plan C Store) (s : Store) (pat input cfg : Val) : Plan C Observation :=
  if MatchRoute.check img then
    match MatchCheckedEntry.promotion img s,compile MatchRoute.entryText with
    | some (_,_,some receiver),some code =>
      (Journal.executePlan (MatchCheckedEntry.entryService img w 0) (entryService w img target prefixFuel resume)
        code 2 0 (MatchCheckedEntry.entryFrame (MatchCheckedEntry.seed s) pat input cfg receiver)).mapValue
          MatchCheckedEntry.observe
    | _,_ => .done none
  else .done none

/-- Once the core resumes on a plan, the checked outer call preserves its
requests and (only after admission) projects the returned journals. -/
private theorem outerContinuation {C : Type} (w : World) (img : Array String)
    (svc : Journal.Service C) (outer : Store) (p : Plan C Store) :
    ((Journal.bindPlan
        (Journal.bindPlan (p.mapValue (fun inner => (inner 0,passBack outer inner))) (fun (v,t) =>
          .done ((store t ⟨0,[]⟩ v).map (1,·))))
        (fun (pc,t) => Journal.executePlan (MatchCheckedEntry.entryService img w 0) svc
          MatchRoute.entryCode 1 pc t)).mapValue observe) = p.mapValue observe := by
  induction p with
  | done ans =>
    cases ans with
    | none => rfl
    | some inner =>
      simp [Plan.mapValue,Journal.bindPlan,store,locate,put,Journal.executePlan,MatchRoute.entryCode,
        assignAll,observe,passBack,Store.set]
  | issue cut next ih =>
    simp only [Plan.mapValue,Journal.bindPlan]
    congr
    funext unit
    exact ih unit

/-- Proof that the checked real public entry, live promotion and actual
numeric prefix reach exactly the supplied continuation. This is plan
equality (including every refusal), not just equality of successful
observations. The runtime inputs are raw caller inputs and fuel. -/
theorem publicPlan_reached {C : Type} {w : World} {img : Array String} {t : Store}
    (gate : MatchRoute.check img = true) (promoted : Promotions.check img #[] .matchBackend = true)
    (resume : Store → Plan C Store) (s : Store) (pat input cfg : Val)
    (reached : follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18,19,21,22]
      (MatchCheckedEntry.coreInitial s pat input cfg) = some t) (extra : Nat) :
    publicPlan w img 22 (11+extra) resume s pat input cfg = (resume t).mapValue observe := by
  let a := entryFrame (seed s) pat input cfg (.node "AutomataBackend" [])
  let outer := entered s pat input cfg
  let svc := entryService w img 22 (11+extra) resume
  let ordinary := MatchCheckedEntry.entryService img w 0
  have promo := Promotions.checked_exact img #[] .matchBackend s promoted
  change promotion img s = some (_,_,some (.node "AutomataBackend" [])) at promo
  have checks := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at checks
  unfold publicPlan
  rw [gate,promo]
  simp only [ite_true,checks.2.2]
  change (Journal.executePlan ordinary svc MatchRoute.entryCode 2 0 a).mapValue observe = _
  have body : Journal.executePlan ordinary svc MatchRoute.entryCode 2 0 a =
      Journal.bindPlan (Journal.next ordinary svc outer MatchRoute.entryCode[0].last)
        (fun (pc,t) => Journal.executePlan ordinary svc MatchRoute.entryCode 1 pc t) := rfl
  rw [body]
  have arg : (MatchRoute.entryCode[0].last) =
      .call ⟨0,[]⟩ "analyze_match_with_backend" [.at ⟨1,[]⟩,.at ⟨2,[]⟩,.at ⟨3,[]⟩,.at ⟨4,[]⟩] 1 := rfl
  rw [arg]
  have config : outer 70 = cfg := by simp [outer,entered,entryFrame,seed,Store.set]
  have child : svc "analyze_match_with_backend" [pat,input,.ref 70 [],backend] outer =
      (corePlan w img 22 (11+extra) resume (MatchCheckedEntry.coreInitial s pat input cfg)).mapValue
        (fun inner => (inner 0,passBack outer inner)) := by
    simp [svc,entryService,config,MatchCheckedEntry.coreInitial,outer]
  have args : ([Arg.at ⟨1,[]⟩,Arg.at ⟨2,[]⟩,Arg.at ⟨3,[]⟩,Arg.at ⟨4,[]⟩].mapM (·.eval ordinary outer)) =
      some [pat,input,.ref 70 [],backend] := by
    simp [outer,entered,entryFrame,seed,Arg.eval,load,locate,walk,sub,Store.set]
  simp only [Journal.next,args,child,corePlan_reached gate resume reached extra]
  exact outerContinuation w img svc outer (resume t)

end RegexRel.OneReader.MatchWorkerBoundary
