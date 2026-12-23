module

public import RegexRel.SourceMatch.Trust.ClassLive
public import RegexRel.SourceMatch.Trust.ClassLiveSiteCuts

/-! An independent class byte limit can refuse a reached union or a
closing reservation. The admitted receipt preserves their visit order. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveSites

open ClassFramesCore (Ending Scan)
open ClassLiveSiteCuts (SiteCut allow ending proposal limitMeter)
open ClassLiveReceipt (Receipt follow)
open ClassUnionBudget (Frame Meter)
open MatchRelB2MirEndpoint (defaultAddress)
open NestedParserStorage (ceiling)
open ParserClassTimeline (unionCut denied classCuts)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)

def finish (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (short : SiteCut → Bool) (invert : Bool) : Ending → Receipt (ParserSites.Result Parsed)
  | .error _ source => .pure (.error (source ()))
  | .refused req => .stop (proposal i req)
  | .closed stop count raw =>
    let published := ClassLive.publication im.base.base policy s i stop invert raw
    match published with
    | .error fault => .pure (.error fault)
    | .ok (rows,_) =>
      ClassLiveSiteCuts.publish short i policy.alphabet raw.capacity rows.length
        (fun _ => .pure (ClassLive.closingValue s i count raw published))

def closeTrace (i : Nat) (alphabet : Alphabet) (ref : ClassUnionBudget.Checked) : List SiteCut :=
  match ref.output with
  | .ok (.ok (rows,_)) =>
    (ClassPublicationTimeline.cuts alphabet ref.meter.retained rows).map (ParserClassTimeline.Cut.close i)
  | _ => []

def run (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i bytes : Nat) : Option (Receipt (ParserSites.Result Parsed)) := do
  let (invert,scanned) ← ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s
    (allow bytes) i
  let finished := ending i (finish im policy s i (denied (fun _ => 0) bytes) invert) scanned.ending
  return finished.prepend (scanned.unions.map (fun r => unionCut i r.frame))

private theorem limit_follow (limits : ParserAllocation.Site → Nat) (bytes i : Nat)
    (final : ClassUnionStorage.Buffer) (frames : List Frame) (close : List SiteCut)
    (next : Receipt α) :
    let bounded := limitMeter bytes final frames
    follow (denied limits bytes) (bounded.accepted.map (unionCut i) ++
      match bounded.result with
      | .ok () => close
      | .error (.overlap f) => [unionCut i f]
      | .error _ => [.unusableOperand i]) next =
    follow (denied limits bytes) (frames.map (unionCut i) ++ close) next := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    dsimp only
    rw [limitMeter]
    by_cases blocked : bytes < frame.liveBytes
    · have fail : denied limits bytes (unionCut i frame) = true := by
        simp [denied,unionCut,blocked]
      rw [ite_eq_left blocked]
      simp only [List.map_nil,List.nil_append,List.map_cons,List.cons_append,follow,
        ClassLiveReceipt.issue,fail,ite_true]
    · have fits : denied limits bytes (unionCut i frame) = false := by
        simp [denied,unionCut,blocked]
      rw [ite_eq_right blocked]
      simp only [List.map_cons,List.cons_append,follow,ClassLiveReceipt.issue,fits,
        Bool.false_eq_true,ite_false]
      rw [ih]

theorem reference_cuts (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (limits : ParserAllocation.Site → Nat) (i bytes : Nat) (next : Receipt α)
    {invert : Bool} {atEnd : Ending} (terminal : ClassLive.Terminal im policy s i invert atEnd)
    (admitted : (ClassLive.reference im policy s i).meter.result = .ok ()) :
    follow (denied limits bytes) (classCuts (ClassPublicationTimeline.run im defaultAddress policy bytes s i) i)
      next =
    follow (denied limits bytes) ((ClassLive.reference im policy s i).meter.accepted.map (unionCut i) ++
      closeTrace i policy.alphabet (ClassLive.reference im policy s i)) next := by
  let ref := ClassLive.reference im policy s i
  let bracket := ClassAllocationPrefix.entries im.base.program im.base.base.norm.classes.sh.esc policy s i
  let bounded := ClassUnionBudget.run im defaultAddress policy bytes s i
  have referenceMeter : ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy (ceiling-1))
      ClassUnionStorage.Buffer.empty bracket.scan.members =
      ⟨ref.meter.accepted,ref.meter.retained,.ok ()⟩ := by
    change ref.meter = _
    change ref.meter.result = .ok () at admitted
    cases known : ref.meter with
    | mk prior kept outcome =>
      rw [known] at admitted
      cases admitted
      rfl
  have metered : bounded.meter = limitMeter bytes ref.meter.retained ref.meter.accepted :=
    ClassLiveSiteCuts.meter_at im policy (ceiling-1) bytes _ _ _ _ referenceMeter
  let closure := closeTrace i policy.alphabet ref
  have same : classCuts (ClassPublicationTimeline.run im defaultAddress policy bytes s i) i =
      bounded.meter.accepted.map (unionCut i) ++
        match bounded.meter.result with
        | .ok () => closure
        | .error (.overlap f) => [unionCut i f]
        | .error _ => [.unusableOperand i] := by
    have core : ∀ budget, (ClassUnionBudget.run im defaultAddress policy budget s i).output =
        (ClassUnionBudget.run im defaultAddress policy budget s i).meter.result.map (fun _ => do
          let stop ← bracket.scan.ending
          match CharsetMatch.publish im.base.base.ops.program im.base.base.norm.program
            im.base.base.norm.classes.program im.base.base.norm.classes.sh.program policy.alphabet
            bracket.inverted (ClassUnionBudget.run im defaultAddress policy budget s i).meter.retained.rows with
          | some (.ok rows) => .ok (rows,stop)
          | _ => .error (ParserSites.abortAt s.state.input i)) := by
      intro budget
      unfold ClassUnionBudget.run
      dsimp only
      cases (ClassUnionBudget.meter (ClassUnionBudget.step im defaultAddress policy budget)
        ClassUnionStorage.Buffer.empty bracket.scan.members).result with
      | error err => rfl
      | ok unit => cases unit; rfl
    -- An admitted meter uses the same final buffer as the unrestricted scan.
    have kept (frames : List Frame) :
        (limitMeter bytes ref.meter.retained frames).result = .ok () →
        (limitMeter bytes ref.meter.retained frames).retained = ref.meter.retained := by
      induction frames with
      | nil => intro _; rfl
      | cons frame rest ih =>
        by_cases short : bytes < frame.liveBytes
        · simp [limitMeter,short]
        · simpa only [limitMeter,short,ite_false] using ih
    unfold ClassPublicationTimeline.run
    dsimp only
    rw [show ClassUnionBudget.run im defaultAddress policy bytes s i = bounded from rfl]
    cases result : bounded.meter.result with
    | error refusal =>
      have blocked : bounded.output = .error refusal := by rw [core bytes,result]; rfl
      rw [blocked]
      cases refusal <;> rfl
    | ok val =>
      cases val
      have retained : bounded.meter.retained = ref.meter.retained := by
        rw [metered]
        exact kept ref.meter.accepted (by rw [← metered]; exact result)
      have sameOutput : bounded.output = ref.output := by
        rw [core bytes,show ref.output = _ from core (ceiling-1),result,
          show (ClassUnionBudget.run im defaultAddress policy (ceiling-1) s i).meter.result = .ok () from admitted,
          show (ClassUnionBudget.run im defaultAddress policy bytes s i).meter.retained =
            (ClassUnionBudget.run im defaultAddress policy (ceiling-1) s i).meter.retained from retained]
      rw [sameOutput]
      cases terminal with
      | fault err source failed value =>
        rw [show ref.output = .ok (.error (source ())) from failed]
        simp [classCuts,closure,closeTrace,failed,ref]
      | closed stop count acc rows raw computed published value =>
        rw [show ref.output = .ok (.ok (rows,stop)) from published]
        unfold closure closeTrace
        rw [show ref.output = .ok (.ok (rows,stop)) from published]
        rw [retained]
        cases deniedAt : ClassPublicationTimeline.firstDenial bytes
            (ClassPublicationTimeline.cuts policy.alphabet ref.meter.retained rows) <;>
          simp [classCuts,deniedAt]
  rw [same,metered]
  exact limit_follow limits bytes i ref.meter.retained ref.meter.accepted closure next

theorem run_exact (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i bytes : Nat) :
    run im policy s i bytes =
      some (follow (denied (fun _ => 0) bytes)
        (classCuts (ClassPublicationTimeline.run im defaultAddress policy bytes s i) i)
        (.pure (ClassCleanup.classNode im.base defaultAddress policy s i).output)) := by
  obtain ⟨inv,next,full,entered,ordinary,accepted,admitted,linked⟩ := ClassLive.reference_scan im policy s i
  obtain ⟨bounded,charged,prefixed⟩ := ClassLiveWalk.limit_prefix im.base.base defaultAddress policy s
    (allow bytes) i _ false next 0 ClassUnionStorage.Buffer.empty full ordinary
  unfold run
  rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ entered,charged]
  simp only [Option.map_some,Bind.bind,Option.bind_some,Pure.pure]
  rw [ClassLiveSiteCuts.prefix_cuts (fun _ => 0) bytes i _ prefixed,reference_cuts im policy s (fun _ => 0)
    i bytes _ linked admitted,ClassLiveReceipt.follow_append,accepted,List.map_map]
  congr 2
  generalize finished : full.ending = atEnd at linked ⊢
  cases linked with
  | fault err source metered value =>
    simp only [ending,finish,closeTrace,metered,follow,value]
  | closed stop count acc rows retained computed metered value =>
    simp only [ending,finish,closeTrace,computed,metered,retained]
    rw [ClassLiveSiteCuts.publish_cuts,value]

end RegexRel.SourceMatch.Trust.ClassLiveSites
