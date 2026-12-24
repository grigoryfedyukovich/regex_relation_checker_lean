module
public import RegexRel.SourceMatch.Trust.RunJournal
public import RegexRel.SourceMatch.Trust.RunFrontOwners

/-! Every denial names its live local owners together with the earlier
successful handoffs. The search retains the tree and graph. Only its two
optional strings move across the worker/report boundary. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42
open LiveBuild (Plan Receipt Built)
open MatchRelG3RawNfa (NativeConfig)
open Resource.FrontendLifetime.Compiler (resident)

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def asPayload : RunWorker.Owner → Option RunReport.Allocation
  | .witness s => some (RunReport.textAllocation .backendWitness s)
  | .relation s => some (RunReport.textAllocation .backendRelation s)
  | _ => none

theorem transfer (actual : ForwardMatch.Worker) :
    ((RunWorker.outputOwners actual).filterMap asPayload).Perm (RunReport.initialOwners actual) := by
  unfold RunWorker.outputOwners RunReport.initialOwners
  change ((_ ++ _ : List RunWorker.Owner).filterMap asPayload).Perm
    (actual.live.report.witness.toList.map (RunReport.textAllocation .backendWitness) ++
     actual.live.report.relation.toList.map (RunReport.textAllocation .backendRelation))
  rw [List.filterMap_append]
  apply List.Perm.trans _ List.perm_append_comm
  apply List.Perm.append
  · cases actual.live.report.relation <;> exact .refl _
  · cases actual.live.report.witness <;> exact .refl _

inductive LocalOwners (before : Front) : List Cut → Cut → Prop where
  | notice (held cost : Nat)
      (retained : held = match before with
        | .ready _ b => resident b.graph.states
        | _ => 0) :
      LocalOwners before [] (.notice held cost)
  | search (n : Nat) (b : Built) (paid : List RunWorker.Cut) (op : RunWorker.Cut)
      (entered : before = .ready n b)
      (owned : paid.foldl RunWorker.Cut.applyOwners [] = op.owners) :
      LocalOwners before (paid.map (Cut.search b)) (.search b op)
  | report (n : Nat) (b : Built) (actual : ForwardMatch.Worker)
      (worker : List RunWorker.Cut) (paid : List RunReport.Cut) (op : RunReport.Cut)
      (entered : before = .ready n b)
      (transferred : worker.foldl RunWorker.Cut.applyOwners [] = RunWorker.outputOwners actual)
      (inherited : ((worker.foldl RunWorker.Cut.applyOwners []).filterMap asPayload).Perm
        (RunReport.initialOwners actual))
      (owned : paid.foldl RunReport.Cut.applyOwners (RunReport.initialOwners actual) = op.owners) :
      LocalOwners before (worker.map (Cut.search b) ++ paid.map (Cut.report b actual)) (.report b actual op)

variable {files : PublicPin.Files} {cfg : NativeConfig} {time : Public.Time} {text input : String}

def LiveOwners (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) (paid : List Cut) (cut : Cut) : Prop :=
  (∃ es op, cut = .prepare op ∧ paid = es.map Cut.prepare ∧
    Before c (parserLimits limits) bytes (policy cfg bytes) cfg text es op) ∨
  (∃ es value lastCuts,
    front c (parserLimits limits) bytes (policy cfg bytes) cfg text = ⟨es,.ok value⟩ ∧
    Admitted cfg text value ∧ FrontInventory (policy cfg bytes) es value ∧
    paid = es.map Cut.prepare ++ lastCuts ∧
    LocalOwners value lastCuts cut)

theorem analyze_owners (c : Live.Certificate files) (time : Public.Time) (caller w : NativeConfig)
    (input : String) (b : Built) (n : Nat) (deny : Cut → Bool) {paid : List Cut} {cut : Cut}
    (stopped : (analyze c time caller w input b).run deny = ⟨paid,.error (.denied cut)⟩) :
    LocalOwners (.ready n b) paid cut := by
  rw [analyze,Plan.run_bind,Plan.run_mapCuts] at stopped
  cases prev : (search c time w input b).run (fun e => deny (.search b e)) with
  | mk xs out =>
    rw [prev] at stopped
    cases out with
    | error f =>
      cases f with
      | invalidDomain => cases stopped
      | denied op =>
        cases stopped
        exact .search n b xs op rfl (RunWorker.live_owners _ _ _ _ _ _ _ prev)
    | ok actual =>
      have moved := RunWorker.handoff _ _ _ _ _ _ _ prev
      have inherited := transfer actual
      rw [← moved] at inherited
      change ((checkReport c time caller w input b actual).mapCuts (Cut.report b actual) |>.run deny
        |>.prepend (xs.map (Cut.search b))) = _ at stopped
      rw [Plan.run_mapCuts] at stopped
      cases next : (checkReport c time caller w input b actual).run (fun e => deny (.report b actual e)) with
      | mk ys result =>
        rw [next] at stopped
        cases result with
        | ok => cases stopped
        | error fault =>
          cases fault with
          | invalidDomain => cases stopped
          | denied op =>
            cases stopped
            exact .report n b actual xs ys op rfl moved inherited (RunReport.live_owners _ _ _ _ _ _ _ _ next)

private theorem map_denied {p : Plan Cut α} {f : α → β} {deny : Cut → Bool} {paid cut}
    (stopped : (p.mapValue f).run deny = ⟨paid,.error (.denied cut)⟩) :
    p.run deny = ⟨paid,.error (.denied cut)⟩ := by
  rw [Plan.run_mapValue] at stopped
  cases h : p.run deny with
  | mk xs out =>
    rw [h] at stopped
    cases out <;> cases stopped
    rfl

private theorem notice_owners (before : Front) (held cost : Nat) (value : Reply) (deny : Cut → Bool)
    (kept : held = match before with
      | .ready _ b => resident b.graph.states
      | _ => 0)
    {paid cut} (stopped : (Plan.issue (.notice held cost) (fun _ => .done (some value))).run deny =
      ⟨paid,.error (.denied cut)⟩) : LocalOwners before paid cut := by
  cases ok : deny (.notice held cost) <;> simp [Plan.run,ok,Receipt.prepend] at stopped
  obtain ⟨rfl,rfl⟩ := stopped
  exact .notice _ _ kept

theorem after_owners (c : Live.Certificate files) (time : Public.Time) (cfg : NativeConfig)
    (input : String) (v : Front) (deny : Cut → Bool) {paid cut}
    (stopped : (after c time cfg input v).run deny = ⟨paid,.error (.denied cut)⟩) :
    LocalOwners v paid cut := by
  cases v with
  | syntaxResult e => exact notice_owners _ _ _ _ _ rfl stopped
  | sizeResult e => exact notice_owners _ _ _ _ _ rfl stopped
  | ready n b =>
    rw [after] at stopped
    split at stopped
    · exact notice_owners _ _ _ _ _ rfl stopped
    · exact analyze_owners _ _ _ _ _ _ n _ (map_denied stopped)

end RegexRel.SourceMatch.Trust.Match42
