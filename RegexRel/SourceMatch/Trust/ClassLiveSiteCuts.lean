module

public import RegexRel.SourceMatch.Trust.ClassLiveReceipt
public import RegexRel.SourceMatch.Trust.ClassLiveWalk

/-! A class reservation has its own byte limit, independent of the parser
slot limits. Refusal keeps the proposal and the preceding accepted cuts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveSiteCuts

open ClassFramesCore (Pending Ending Resumption)
open ClassLiveWalk (Prefix)
open ClassLiveReceipt (Receipt issue follow)
open ClassUnionStorage (Buffer)
open ClassUnionBudget (Frame Meter)
open NestedParserStorage (ceiling)
open MatchRelB2MirEndpoint (defaultAddress)
open RegexSourceLanguage (Policy)
open ParserClassTimeline (Cut unionCut denied)
open ClassPublicationTimeline (Stage domainSlots pushSlots)

abbrev SiteCut := Cut

def allow (bytes : Nat) (req : Pending) : Bool := !(decide (bytes < req.liveBytes))

def proposal (i : Nat) (req : Pending) : Cut := unionCut i req.proposed

def ending (i : Nat) (finish : Ending → Receipt α) : Ending → Receipt α
  | .refused req => .stop (proposal i req)
  | done => finish done

def publishCut (short : SiteCut → Bool) (i : Nat) (stage : Stage) (slots : Nat)
    (next : Unit → Receipt α) : Receipt α :=
  issue short (.close i ⟨stage,slots⟩) next

def push (short : SiteCut → Bool) (i raw domain : Nat) (next : Unit → Receipt α) :
    Nat → Nat → Receipt α
  | _, 0 => next ()
  | j, n+1 => publishCut short i (.push j) (raw+domain+pushSlots j)
      (fun _ => push short i raw domain next (j+1) n)

def publish (short : SiteCut → Bool) (i : Nat) (alphabet : Alphabet) (raw count : Nat)
    (next : Unit → Receipt α) : Receipt α :=
  let domain := domainSlots alphabet
  publishCut short i .copyDomain (raw+domain) fun _ =>
  publishCut short i .sortDomain (raw+domain) fun _ =>
  publishCut short i .reserveDomain (raw+2*domain) fun _ =>
  publishCut short i .releaseInput (raw+domain) fun _ =>
  push short i raw domain (fun _ =>
    let built := ClassUnionStorage.pushCapacity count
    publishCut short i .releaseDomain (raw+built) fun _ =>
    publishCut short i .moveToExpr (raw+built) fun _ =>
    publishCut short i .releaseAccumulator built next) 0 count

theorem push_cuts (short : SiteCut → Bool) (i raw domain : Nat) (next : Unit → Receipt α)
    (j n : Nat) :
    push short i raw domain next j n =
      follow short ((List.range' j n).map (fun k => .close i ⟨.push k,raw+domain+pushSlots k⟩))
        (next ()) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [push,List.range'_succ,List.map_cons,follow]
    apply congrArg (publishCut short i (.push j) _)
    funext _
    exact ih (j+1)

theorem publish_cuts (short : SiteCut → Bool) (i : Nat) (alphabet : Alphabet) (raw : Buffer)
    (rows : List Interval) (next : Unit → Receipt α) :
    publish short i alphabet raw.capacity rows.length next =
      follow short ((ClassPublicationTimeline.cuts alphabet raw rows).map (.close i)) (next ()) := by
  simp only [publish,push_cuts,ClassPublicationTimeline.cuts,List.map_append,List.map_map,
    List.range_eq_range',ClassLiveReceipt.follow_append]
  rfl

theorem prefix_cuts (limits : ParserAllocation.Site → Nat) (bytes i : Nat)
    (finish : Ending → Receipt α) {full bounded : List Resumption} {complete result : Ending}
    (matched : Prefix (allow bytes) full complete bounded result) :
    (ending i finish result).prepend (bounded.map (fun r => unionCut i r.frame)) =
      follow (denied limits bytes) (full.map (fun r => unionCut i r.frame))
        (ending i finish complete) := by
  induction matched with
  | done => rfl
  | admit req row prior later paid charged prefixed ih =>
    have fits : denied limits bytes (unionCut i row.frame) = false := by
      simpa [allow,charged.2,denied,unionCut] using paid
    rw [List.map_cons,List.map_cons,follow,issue,fits]
    change _ = (follow (denied limits bytes) (prior.map (fun r => unionCut i r.frame))
      (ending i finish _)).prepend [unionCut i row.frame]
    rw [← ih]
    rfl
  | deny req row prior full blocked charged =>
    have fails : denied limits bytes (unionCut i row.frame) = true := by
      simpa [allow,charged.2,denied,unionCut] using blocked
    have same : proposal i req = unionCut i row.frame := by
      change Cut.union i req.request.classBlock req.request.slots req.liveBytes =
        Cut.union i row.frame.request.classBlock row.frame.request.slots row.frame.liveBytes
      rw [charged.1,charged.2]
    simp only [List.map_cons,follow,issue,fails,ite_true,ending,same]
    rfl

def limitMeter (bytes : Nat) (final : Buffer) : List Frame → Meter
  | [] => ⟨[],final,.ok ()⟩
  | f :: tail =>
    if bytes < f.liveBytes then ⟨[],f.before,.error (.overlap f)⟩
    else
      let rest := limitMeter bytes final tail
      ⟨f :: rest.accepted,rest.retained,rest.result⟩

theorem step_at (im : ClassAllocation.Image mir) (policy : Policy)
    (large bytes : Nat) (before : Buffer) (entry : ClassAllocationPrefix.Operand) (frame : Frame)
    (success : ClassUnionBudget.step im defaultAddress policy large before entry = .ok frame) :
    ClassUnionBudget.step im defaultAddress policy bytes before entry =
      if bytes < frame.liveBytes then .error (.overlap frame) else .ok frame := by
  unfold ClassUnionBudget.step at success ⊢
  cases built : ClassUnionBudget.prepare im defaultAddress policy before entry with
  | error err => simp [built,Except.mapError,Bind.bind,Except.bind] at success
  | ok f =>
    simp only [built,Except.mapError,Bind.bind,Except.bind] at success ⊢
    split at success
    · contradiction
    · rename_i fits
      split at success
      · contradiction
      · cases Except.ok.inj success
        rw [ite_eq_right fits]
        split <;> rfl

theorem meter_at (im : ClassAllocation.Image mir) (policy : Policy)
    (large bytes : Nat) (before : Buffer) (entries : List ClassAllocationPrefix.Operand)
    (frames : List Frame) (final : Buffer)
    (success : ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy large) before entries =
      ⟨frames,final,.ok ()⟩) :
    ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy bytes) before entries =
      limitMeter bytes final frames := by
  induction entries generalizing before frames with
  | nil =>
    cases success
    rfl
  | cons entry rest ih =>
    rw [ClassUnionBudget.meter] at success ⊢
    cases step : ClassUnionBudget.step im defaultAddress policy large before entry with
    | error err => rw [step] at success; cases success
    | ok frame =>
      rw [step] at success
      dsimp only at success
      cases later : ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy large) frame.after rest with
      | mk accepted kept result =>
        rw [later] at success
        cases success
        rw [step_at im policy large bytes before entry frame step,limitMeter]
        have retry := ih frame.after accepted later
        by_cases denied : bytes < frame.liveBytes
        · have retained : frame.before = before := by
            unfold ClassUnionBudget.step ClassUnionBudget.prepare at step
            cases lower : ClassAllocationPrefix.lower im.base.base defaultAddress policy entry with
            | error fault => simp [lower,Except.mapError,Bind.bind,Except.bind] at step
            | ok pair =>
              obtain ⟨tok,rows⟩ := pair
              simp only [lower,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure] at step
              split at step
              · contradiction
              · split at step
                · contradiction
                · cases Except.ok.inj step
                  rfl
          rw [ite_eq_left denied,ite_eq_left denied,retained]
        · rw [ite_eq_right denied,ite_eq_right denied]
          exact congrArg (fun (tail : Meter) => (⟨frame :: tail.accepted,tail.retained,tail.result⟩ : Meter)) retry

end RegexRel.SourceMatch.Trust.ClassLiveSiteCuts
