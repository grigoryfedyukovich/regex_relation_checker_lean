module

public import RegexRel.SourceMatch.Trust.RunPlan

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RunReport

open LiveBuild (Plan Phase)

inductive Site where
  | witnessValue | witnessRelation | backendName | backendVersion | backendOrientation
  | diagnosticId | diagnosticMessage | assumptionTable | assumption (index : Nat)
  | diagnosticInput | backendWitness | backendRelation | replaySeen | replayTargets | replayVisited | replayStack | replaySubset
  | replacementRelation | mismatchText | release (phase : Phase)
  deriving DecidableEq, Repr

def Site.phase : Site → Phase
  | .replaySeen | .replayTargets | .replayVisited | .replayStack | .replaySubset => .replay
  | .release phase => phase
  | _ => .report

structure Allocation where
  site : Site
  bytes : Nat
  deriving DecidableEq, Repr

structure Cut where
  request : Allocation
  owners : List Allocation
  released : List Allocation
  deriving DecidableEq, Repr

def Cut.site (c : Cut) : Site := c.request.site

def Cut.bytes (c : Cut) : Nat := c.request.bytes

def Cut.phase (c : Cut) : Phase := c.site.phase

def Cut.liveBytes (c : Cut) : Nat := (c.owners.map Allocation.bytes).sum + c.bytes

def issue (owners : List Allocation) (site : Site) (bytes : Nat)
    (next : Unit → Plan Cut α) : Plan Cut α :=
  if bytes = 0 then next () else .issue ⟨⟨site, bytes⟩, owners, []⟩ next

@[simp] theorem issue_result (owners : List Allocation) (site : Site) (bytes : Nat)
    (next : Unit → Plan Cut α) :
    (issue owners site bytes next).result = (next ()).result := by
  unfold issue
  split <;> rfl

def reserve (owners : List Allocation) :
    List Allocation → (List Allocation → Plan Cut α) → Plan Cut α
  | [], next => next owners
  | request :: remaining, next =>
    if request.bytes = 0 then reserve owners remaining next
    else .issue ⟨request, owners, []⟩ fun _ => reserve (request :: owners) remaining next

@[simp] theorem reserve_result (owners requests : List Allocation)
    (next : List Allocation → Plan Cut α) :
    (reserve owners requests next).result =
      (next ((requests.filter (·.bytes != 0)).reverse ++ owners)).result := by
  induction requests generalizing owners with
  | nil => rfl
  | cons request rest ih =>
    by_cases zero : request.bytes = 0
    · simp [reserve, zero, ih]
    · simp [reserve, zero, Plan.result, ih, List.append_assoc]

def Cut.allocated (cut : Cut) : List Allocation :=
  match cut.site with
  | .release _ => []
  | _ => [cut.request]

def Cut.applyOwners (owners : List Allocation) (cut : Cut) : List Allocation :=
  cut.allocated ++ cut.released.foldl List.erase owners

def Cut.denied (limits : Site → Nat) (held room : Nat) (cut : Cut) : Bool :=
  match cut.site with
  | .release _ => false
  | site => decide (limits site < cut.bytes ∨ room < held + cut.liveBytes)

def releaseCut (owners released : List Allocation) (phase : Phase) : Cut :=
  ⟨⟨.release phase,0⟩,owners,released⟩

/-- Expire the preceding call's temporary allocations before the next
allocation request. The tracked inventory is computed by applying releases
and admitted requests to the inventory inherited from the backend. -/
def track : List Allocation → Plan Cut α → Plan Cut α
  | _, .done out => .done out
  | owners, .issue raw next =>
    let expired := raw.owners.foldl List.erase owners
    let gone := releaseCut owners expired raw.phase
    let remaining := gone.applyOwners owners
    let cut := {raw with owners := remaining}
    let proceed := fun _ : Unit =>
      .issue cut fun u => track (cut.applyOwners remaining) (next u)
    if expired.isEmpty then proceed () else .issue gone proceed

@[simp] theorem track_result (owners : List Allocation) (p : Plan Cut α) :
    (track owners p).result = p.result := by
  induction p generalizing owners with
  | done out => rfl
  | issue raw next ih =>
    rw [track]
    dsimp only
    split <;> exact ih () _

theorem tracked_owners {p : Plan Cut α} {deny : Cut → Bool} {owners : List Allocation}
    {paid : List Cut} {cut : Cut}
    (stopped : (track owners p).run deny = ⟨paid,.error (.denied cut)⟩) :
    paid.foldl Cut.applyOwners owners = cut.owners := by
  induction p generalizing owners paid with
  | done out => cases out <;> cases stopped
  | issue raw next ih =>
    let expired := raw.owners.foldl List.erase owners
    let gone := releaseCut owners expired raw.phase
    let remaining := gone.applyOwners owners
    let request := {raw with owners := remaining}
    have requestCase (known : List Allocation) (same : known = remaining) {paidHere : List Cut}
        (stoppedRequest : (Plan.issue request fun u =>
          track (request.applyOwners remaining) (next u)).run deny =
            ⟨paidHere,.error (.denied cut)⟩) :
        paidHere.foldl Cut.applyOwners known = cut.owners := by
      subst known
      cases hit : deny request with
      | true =>
        simp only [Plan.run, hit, ↓reduceIte, LiveBuild.Receipt.mk.injEq, Except.error.injEq,
          LiveBuild.Fault.denied.injEq] at stoppedRequest
        obtain ⟨rfl,rfl⟩ := stoppedRequest
        rfl
      | false =>
        cases ran : (track (request.applyOwners remaining) (next ())).run deny with
        | mk paidNext out =>
          simp only [Plan.run, hit, Bool.false_eq_true, ↓reduceIte, ran, LiveBuild.Receipt.prepend,
            List.singleton_append, LiveBuild.Receipt.mk.injEq] at stoppedRequest
          obtain ⟨rfl,rfl⟩ := stoppedRequest
          rw [List.foldl_cons]
          exact ih () ran
    change (if expired.isEmpty then Plan.issue request (fun u =>
      track (request.applyOwners remaining) (next u))
      else Plan.issue gone (fun _ => Plan.issue request (fun u =>
        track (request.applyOwners remaining) (next u)))).run deny = _ at stopped
    cases empty : expired.isEmpty with
    | true =>
      simp only [empty, ↓reduceIte] at stopped
      have zero := List.isEmpty_iff.mp empty
      apply requestCase owners _ stopped
      simp [remaining, gone, releaseCut, Cut.applyOwners, Cut.allocated, Cut.site, zero]
    | false =>
      simp only [empty, Bool.false_eq_true, ↓reduceIte] at stopped
      cases hit : deny gone with
      | true =>
        simp only [Plan.run, hit, ↓reduceIte, LiveBuild.Receipt.mk.injEq, Except.error.injEq,
          LiveBuild.Fault.denied.injEq] at stopped
        obtain ⟨rfl,rfl⟩ := stopped
        rfl
      | false =>
        cases ran : (Plan.issue request fun u =>
            track (request.applyOwners remaining) (next u)).run deny with
        | mk paidNext out =>
          change (if deny gone then ⟨[],.error (.denied gone)⟩
            else ((Plan.issue request fun u => track (request.applyOwners remaining) (next u)).run
              deny).prepend [gone]) = _ at stopped
          simp only [hit, Bool.false_eq_true, ↓reduceIte, ran, LiveBuild.Receipt.prepend,
            List.singleton_append, LiveBuild.Receipt.mk.injEq] at stopped
          obtain ⟨rfl,rfl⟩ := stopped
          rw [List.foldl_cons]
          exact requestCase remaining rfl ran

end RegexRel.SourceMatch.Trust.RunReport
