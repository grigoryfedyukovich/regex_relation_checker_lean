module

public import RegexRel.SourceMatch.Trust.ClassLivePublication
public import RegexRel.SourceMatch.Trust.ClassLiveSites
public import RegexRel.SourceMatch.Trust.ClassLoopFuel

/-! Run the guarded class publisher with either the shared parser byte
scope or the independent class byte limit. The whole ledger or receipt
agrees with the reference at every checked class entry. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLivePublicationRun

open ClassLivePublication (finish finishReversed endRows endRowsWithCapacity byCount)
open ClassFramesCore (Pending Ending Scan Resumption)
open ClassUnionStorage (Buffer ready)
open ClassLiveReceipt (Receipt)
open ClassLiveSiteCuts (SiteCut allow ending)
open ClassLiveWalk (admits ofScan Prefix)
open MatchRelB2MirEndpoint (defaultAddress Address)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)
open ParserSites (Result abortAt)
open ParserClassTimeline (denied unionCut)
open OnlineCuts (Ledger Scope Plan issue succeed)
open NestedParserStorage (ceiling)

theorem global_pushes (scope : Scope) (i raw domain : Nat) (next : Unit → Ledger α)
    (j n : Nat) :
    ClassLivePublicationLoop.pushes
      (fun k => OnlinePublication.request scope i raw (.push k) (raw+domain+ClassPublicationTimeline.pushSlots k))
      next j n = OnlinePublication.pushes scope i raw domain next j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [ClassLivePublicationLoop.pushes,OnlinePublication.pushes]
    apply congrArg (OnlinePublication.request scope i raw (.push j) _)
    funext _
    exact ih _

theorem local_pushes (short : SiteCut → Bool) (i raw domain : Nat) (next : Unit → Receipt α)
    (j n : Nat) :
    ClassLivePublicationLoop.pushes
      (fun k => ClassLiveSiteCuts.publishCut short i (.push k) (raw+domain+ClassPublicationTimeline.pushSlots k))
      next j n = ClassLiveSiteCuts.push short i raw domain next j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [ClassLivePublicationLoop.pushes,ClassLiveSiteCuts.push]
    apply congrArg (ClassLiveSiteCuts.publishCut short i (.push j) _)
    funext _
    exact ih _

def chargeEnd (scope : Scope) (i bytes : Nat) (value : Unit → Result Parsed) :
    Ledger (Result (Parsed × Nat)) :=
  issue scope .classEnd i bytes fun _ => succeed ((value ()).map fun tree => (tree,bytes))

theorem handoff_known (scope : Scope) (i bytes : Nat) (out : Result (Buffer × Nat))
    (value : Unit → Result Parsed)
    (matched : OnlinePublication.payment (.ok out) (value ()) = (bytes,true)) :
    OnlinePublication.handoff i out value scope = chargeEnd scope i bytes value := by
  unfold OnlinePublication.handoff chargeEnd
  dsimp only
  rw [matched]
  rfl

private theorem close_payment (s : ClassRoute.Ready) (i stop count : Nat) (raw : Buffer)
    (out : List Interval) (shape : RustIntervals.Normalized out) :
    OnlinePublication.payment (.ok (.ok (ClassPublicationStorage.published out,stop)))
      (ClassLive.closingValue s i count raw (.ok (out,stop))) =
      ((ClassPublicationStorage.published out).bytes,true) := by
  rw [ClassLive.closingValue,ClassFrames.close_tree_return _ _ _ _ _ _ shape]
  simp [OnlinePublication.payment,ClassFrames.tree,ClassPublicationStorage.published]

def globalFinish (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (scope : Scope) (invert : Bool) : Ending → Ledger (Result (Parsed × Nat))
  | .closed stop count raw =>
    finishReversed im policy.alphabet invert raw (OnlinePublication.request scope i raw.capacity)
      (fun slots reversed => chargeEnd scope i (8 * slots)
        (fun _ => ClassLive.closingValue s i count raw (.ok (reversed.reverse,stop))))
      (fun _ => chargeEnd scope i 0 (fun _ => .error (abortAt s.state.input i)))
  | .error _ source => chargeEnd scope i 0 (fun _ => .error (source ()))
  | .refused p => ⟨[],.error (ClassLiveWalk.proposal scope 0 p)⟩

def localFinish (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (short : SiteCut → Bool) (invert : Bool) : Ending → Receipt (Result Parsed)
  | .closed stop count raw =>
    finish im.base.base policy.alphabet invert raw (ClassLiveSiteCuts.publishCut short i)
      (fun out => .pure (ClassLive.closingValue s i count raw (.ok (out,stop))))
      (fun _ => .pure (.error (abortAt s.state.input i)))
  | other => ClassLiveSites.finish im policy s i short invert other

def closedReady : Ending → Prop
  | .closed _ _ acc => ready acc.rows
  | _ => True

theorem global_finish (im : CharsetMatch.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat)
    (scope : Scope) (inv : Bool) (atEnd : Ending) (shape : closedReady atEnd) :
    globalFinish im policy s i scope inv atEnd = ClassLive.finish im policy s i scope inv atEnd := by
  cases atEnd with
  | error err source =>
    rw [globalFinish,ClassLive.finish,OnlinePublication.finish]
    exact (handoff_known _ _ _ _ _ rfl).symm
  | refused => rfl
  | closed stop count acc =>
    let out := if inv then RustCharsetAlphabet.complement policy.alphabet acc.rows
      else RustCharsetAlphabet.clipped policy.alphabet acc.rows
    obtain ⟨read,normal⟩ := ClassFramesRows.publish_rows im policy.alphabet inv acc.rows shape
    change CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
      im.norm.classes.sh.program policy.alphabet inv acc.rows = some (.ok out) at read
    change ready out at normal
    rw [globalFinish,ClassLivePublication.finish_reversed_exact im _ _ _ shape read,ClassLive.finish,
      ClassLive.publication,read,OnlinePublication.finish]
    have charged := handoff_known scope i (ClassPublicationStorage.published out).bytes
      (.ok (ClassPublicationStorage.published out,stop))
      (fun _ => ClassLive.closingValue s i count acc (.ok (out,stop)))
      (close_payment s i stop count acc out normal.2)
    simp only [byCount,ClassLivePublication.domainPhase,global_pushes,endRows,endRowsWithCapacity,
      OnlinePublication.publish,List.reverse_reverse,charged]
    rfl

theorem local_finish (im : ClassAllocation.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) (short : SiteCut → Bool) (inv : Bool)
    (atEnd : Ending) (shape : closedReady atEnd) :
    localFinish im policy s i short inv atEnd = ClassLiveSites.finish im policy s i short inv atEnd := by
  cases atEnd with
  | error => rfl
  | refused => rfl
  | closed stop count acc =>
    obtain ⟨out,read,_⟩ := ClassLivePublication.rows_exact im.base.base policy.alphabet inv acc.rows shape
    rw [localFinish,ClassLivePublication.finish_exact im.base.base _ _ _ shape read,ClassLiveSites.finish,
      ClassLive.publication,read]
    simp only [byCount,ClassLivePublication.domainPhase,local_pushes,endRows,endRowsWithCapacity,ClassLiveSiteCuts.publish]

private theorem prefix_ready (gate : Pending → Bool) {original bounded : List Resumption}
    {full localEnd : Ending} (witness : Prefix gate original full bounded localEnd)
    (shape : closedReady full) : closedReady localEnd := by
  induction witness with
  | done => exact shape
  | admit _ _ _ _ _ _ _ ih => exact ih shape
  | deny => trivial

theorem scan_ready (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (gate : Pending → Bool) (i : Nat) (invert : Bool) (out : Scan)
    (ran : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s gate i =
      some (invert,out)) : closedReady out.ending := by
  obtain ⟨inv,next,full,start,fullRun,_,_,_⟩ := ClassLive.reference_scan im policy s i
  obtain ⟨bounded,limited,projected⟩ := ClassLiveWalk.limit_prefix im.base.base defaultAddress policy s
    gate i _ false next 0 Buffer.empty full fullRun
  have limitedScan : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s gate i =
      some (inv,bounded) := by
    rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ start,limited]
    rfl
  rw [ran] at limitedScan
  cases (Prod.mk.inj (Option.some.inj limitedScan)).2
  apply prefix_ready gate projected
  obtain ⟨previous,unrestricted,related⟩ := ClassFrames.scan_projects im.base.base defaultAddress policy s i
  rw [ClassFrames.scan_at _ _ _ _ _ _ _ _ _ start,fullRun] at unrestricted
  change some (inv,full) = _ at unrestricted
  cases (Prod.mk.inj (Option.some.inj unrestricted)).2
  have ending := related.ending
  unfold ClassLoopFrames.EndProject at ending
  split at ending
  · rw [ending]; trivial
  · obtain ⟨acc,_,_,closed,shape,_⟩ := ending
    rw [closed]
    exact shape

def classPlan (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Plan Parsed := fun scope =>
  match ClassLoopFuel.scan ParserReleases.canonical im.base.base defaultAddress policy s (admits scope) i with
  | some (invert,scanned) => ofScan scope (globalFinish im.base.base policy s i scope invert) 0 scanned
  | none => issue scope .classEnd i ceiling fun _ => succeed (.error (abortAt s.state.input i))

private theorem receipts_congr (scope : Scope) (one two : Ending → Ledger α)
    (i : Nat) (history : List Resumption) (result : Ending) (same : one result = two result) :
    ClassLiveWalk.receipts scope one i history result = ClassLiveWalk.receipts scope two i history result := by
  induction history generalizing i with
  | nil => cases result <;> simp only [ClassLiveWalk.receipts,ClassLiveWalk.ending,same]
  | cons r tail ih => rw [ClassLiveWalk.receipts,ClassLiveWalk.receipts,ih]

theorem global_exact (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    classPlan im policy s i = ClassLive.classPlan im policy s i := by
  funext scope
  unfold classPlan ClassLive.classPlan
  rw [ClassLoopFuel.scan_exact]
  cases ran : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s (admits scope) i with
  | none => rfl
  | some pair =>
    obtain ⟨inv,scanned⟩ := pair
    apply receipts_congr
    exact global_finish _ _ _ _ _ _ _ (scan_ready im policy s (admits scope) i inv scanned ran)

def siteRun (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i classBytes : Nat) : Option (Receipt (Result Parsed)) := do
  let (inv,scanned) ← ClassLoopFuel.scan ParserReleases.canonical im.base.base defaultAddress policy s
    (allow classBytes) i
  let finished := ending i (localFinish im policy s i (denied (fun _ => 0) classBytes) inv) scanned.ending
  return finished.prepend (scanned.unions.map (fun r => unionCut i r.frame))

theorem site_exact (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i classBytes : Nat) : siteRun im policy s i classBytes = ClassLiveSites.run im policy s i classBytes := by
  unfold siteRun ClassLiveSites.run
  rw [ClassLoopFuel.scan_exact]
  cases read : ClassFrames.scan ParserReleases.canonical im.base.base defaultAddress policy s (allow classBytes) i with
  | none => rfl
  | some pair =>
    obtain ⟨inv,scanned⟩ := pair
    have shape := scan_ready im policy s (allow classBytes) i inv scanned read
    simp only [Bind.bind,Option.bind_some,Pure.pure]
    congr 2
    have same := local_finish im policy s i (denied (fun _ => 0) classBytes) inv scanned.ending shape
    generalize scanned.ending = atEnd at same ⊢
    cases atEnd <;> simp only [ending,same]

theorem represents (im : ClassAllocation.Image mir) (policy : Policy) (s : ClassRoute.Ready) :
    OnlineCuts.ClassPlan im policy s.state.input s (classPlan im policy s) := by
  intro i opened
  rw [global_exact]
  exact ClassLive.represents im policy s i opened

end RegexRel.SourceMatch.Trust.ClassLivePublicationRun
