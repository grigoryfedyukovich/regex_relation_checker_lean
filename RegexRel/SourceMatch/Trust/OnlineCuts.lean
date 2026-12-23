module

public import RegexRel.SourceMatch.Trust.LiveBudget

/-! The online parser checks a single request before entering its continuation.
A scope records the allocations of suspended calls. The numeric view erases
site and owner information only after running the checked computation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineCuts

open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending)
open NestedParserStorage (exceeds)
open LiveBudget (View step follow)
open ParserSites (Result)

inductive Owner where
  | cursor (bytes : Nat)
  | seed (pos : Nat)
  | concat (pos : Nat) (pending : Pending)
  | branches (pos : Nat) (pending : Pending)
  | finalizing (pos : Nat) (pending : Pending)

def Owner.bytes : Owner → Nat
  | .cursor bytes => bytes
  | .seed _ => (Pending.first 0).live
  | .concat _ pending | .branches _ pending => pending.live
  | .finalizing _ pending => pending.live - pending.retained

inductive Site where
  | collect | cutoff | leaf | group | repeat
  | concatPush (pending : Pending) (incoming : Nat)
  | concatEnd | concatReturn | initialize (incoming : Nat)
  | altPush (pending : Pending) (incoming : Nat)
  | branchesEnd | branchReturn | altReturn | finish
  | classUnion (frame : ClassUnionBudget.Frame)
  | classPublish (stage : ClassPublicationTimeline.Stage) (capacity : Nat)
  | classEnd

structure Scope where
  room : Nat
  held : Nat
  owners : List Owner

def Scope.push (scope : Scope) (owner : Owner) : Scope :=
  ⟨scope.room, scope.held + owner.bytes, owner :: scope.owners⟩

structure Request where
  scope : Scope
  site : Site
  pos : Nat
  proposed : Nat

def Request.bytes (request : Request) : Nat :=
  request.scope.held + request.proposed

structure Ledger (α : Type) where
  paid : List Request
  result : Except Request α

abbrev Plan (α : Type) := Scope → Ledger (Result (α × Nat))

def succeed (x : α) : Ledger α := ⟨[], .ok x⟩

def prepend (prior : List Request) (later : Ledger α) : Ledger α :=
  ⟨prior ++ later.paid, later.result⟩

def issue (scope : Scope) (site : Site) (pos proposed : Nat) (next : Unit → Ledger α) :
    Ledger α :=
  let request : Request := ⟨scope,site,pos,proposed⟩
  if exceeds scope.room request.bytes then ⟨[], .error request⟩
  else prepend [request] (next ())

def chain (ledger : Ledger α) (next : α → Ledger β) : Ledger β :=
  match ledger.result with
  | .error refused => ⟨ledger.paid,.error refused⟩
  | .ok value => prepend ledger.paid (next value)

def inspect (ledger : Ledger α) : View α :=
  (ledger.paid.map Request.bytes,ledger.result.mapError Request.bytes)

def observe (site : Site) (pos bytes : Nat) (next : Unit → Plan α) : Plan α :=
  fun scope => issue scope site pos bytes (fun _ => next () scope)

def charge (site : Site) (pos bytes : Nat) (value : Unit → Result α) : Plan α :=
  fun scope => issue scope site pos bytes (fun _ => succeed ((value ()).map fun x => (x,bytes)))

def done (site : Site) (pos bytes : Nat) (value : Unit → α) : Plan α :=
  charge site pos bytes (fun _ => .ok (value ()))

def hold (owner : Owner) (plan : Plan α) : Plan α :=
  fun scope => plan (scope.push owner)

def after (plan : Plan α) (next : α → Nat → Plan β) : Plan β :=
  fun scope => chain (plan scope) fun
    | .error fault => succeed (.error fault)
    | .ok (x,bytes) => next x bytes scope

def Models (plan : Plan α) (meter : Meter α) : Prop :=
  ∀ scope, inspect (plan scope) = follow scope.room (meter.hold scope.held).cuts ([],.ok meter.output)

theorem issue_exact (scope : Scope) (site : Site) (pos bytes : Nat) (next : Unit → Ledger α) :
    inspect (issue scope site pos bytes next) = step scope.room (scope.held + bytes) (inspect (next ())) := by
  unfold issue step
  dsimp only [Request.bytes]
  by_cases hit : exceeds scope.room (scope.held + bytes) = true <;>
    simp [hit,inspect,prepend,Request.bytes]

theorem observe_exact (site : Site) (pos bytes : Nat) (next : Unit → Plan α) {m : Meter α}
    (modeled : Models (next ()) m) : Models (observe site pos bytes next) (m.observe bytes) := by
  intro scope
  rw [observe,issue_exact,modeled scope]
  rfl

theorem charge_exact (site : Site) (pos bytes : Nat) (value : Unit → Result α) :
    Models (charge site pos bytes value) (Meter.charge (value ()) bytes) := by
  intro scope
  rw [charge,issue_exact]
  rfl

theorem done_exact (site : Site) (pos bytes : Nat) (value : Unit → α) :
    Models (done site pos bytes value) (Meter.done (value ()) bytes) :=
  charge_exact site pos bytes (fun _ => .ok (value ()))

theorem hold_exact (owner : Owner) {plan : Plan α} {meter : Meter α}
    (modeled : Models plan meter) : Models (hold owner plan) (meter.hold owner.bytes) := by
  intro scope
  rw [hold, modeled]
  simp [Scope.push,Meter.hold,List.map_map,Function.comp_def,Nat.add_assoc]

def viewChain (prior : View (Result (α × Nat))) (next : α → Nat → View (Result (β × Nat))) :
    View (Result (β × Nat)) :=
  match prior.2 with
  | .error stopped => (prior.1,.error stopped)
  | .ok (.error fault) => (prior.1,.ok (.error fault))
  | .ok (.ok (x,bytes)) => (prior.1 ++ (next x bytes).1,(next x bytes).2)

theorem inspect_after (plan : Plan α) (next : α → Nat → Plan β) (scope : Scope) :
    inspect (after plan next scope) =
      viewChain (inspect (plan scope)) (fun x bytes => inspect (next x bytes scope)) := by
  unfold after chain inspect viewChain
  cases h : (plan scope).result with
  | error => rfl
  | ok result =>
    cases result with
    | error => simp [succeed,prepend]
    | ok value => cases value; simp [prepend]

private theorem view_step (room bytes : Nat) (prior : View (Result (α × Nat)))
    (next : α → Nat → View (Result (β × Nat))) :
    viewChain (step room bytes prior) next = step room bytes (viewChain prior next) := by
  unfold step
  split
  · rfl
  · obtain ⟨paid,outcome⟩ := prior
    rcases outcome with exceeded | exhausted | ⟨x,kept⟩ <;> rfl

theorem view_follow (room : Nat) (cuts : List Nat) (prior : View (Result (α × Nat)))
    (next : α → Nat → View (Result (β × Nat))) :
    viewChain (follow room cuts prior) next = follow room cuts (viewChain prior next) := by
  induction cuts with
  | nil => rfl
  | cons bytes cuts ih =>
    change viewChain (step room bytes (follow room cuts prior)) next = _
    rw [view_step,ih]
    rfl

theorem after_exact {plan : Plan α} {meter : Meter α} {next : α → Nat → Plan β}
    {spec : α → Nat → Meter β} (modeled : Models plan meter)
    (continues : ∀ x bytes, Models (next x bytes) (spec x bytes)) :
    Models (after plan next) (meter.after spec) := by
  intro scope
  rw [inspect_after,modeled,view_follow]
  have cuts : (meter.hold scope.held).cuts = meter.cuts.map (scope.held + ·) := rfl
  rw [cuts]
  cases outcome : meter.output with
  | error fault =>
    simp [viewChain,Meter.after,Meter.hold,outcome,Except.map,Bind.bind,Except.bind]
  | ok value =>
    obtain ⟨x,bytes⟩ := value
    simp only [viewChain,List.nil_append,Meter.after,Meter.hold,outcome,Except.map,
      Bind.bind,Except.bind,List.map_append,LiveBudget.followed,continues x bytes scope]

end RegexRel.SourceMatch.Trust.OnlineCuts
