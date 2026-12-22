module

public import RegexRel.SourceMatch.Resource.ForwardSortTree
public import RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission

/-! Replay every reached sort from its collected words. Bind each replay
and its represented stack cut to the already checked worker receipt. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission

open SourceRelation SourceRelation.Checked RelationEvidence
open ForwardSortFrames (Frame quickFuel)
open ForwardSortDepth (SliceCut)
open ForwardSortImage (Plan)
open ForwardSortTree (Tree Valid build)
open ForwardSortAdmission (words callerCost workerPrefix)
open ForwardSortSliceAdmission (SiteFits)
open ForwardRepresentativeStorage (Site Sites liveCells)
open ForwardInPlaceCollect (backing refs)
open BudgetedHeaders (Limit Ran)
open MeteredRoute (Price carry)
open HeaderRoute (Launch)
open RouteEnvelope (env)
open MatchRelG3CliEndpoint (Format)
open RustNfaRepresentatives (raw)

inductive SortReplay where
  | tiny
  | insertion
  | existingRun
  | quick (tree : Tree)
  deriving Repr, DecidableEq

def replay (items : List Nat) : Option SortReplay :=
  if items.length < 2 then some .tiny
  else if items.length ≤ 20 then some .insertion
  else if ForwardSortOperands.existingRun items then some .existingRun
  else (build items none (quickFuel items.length)).map .quick

inductive Result (items : List Nat) : SortReplay → Prop where
  | tiny (short : items.length < 2) : Result items .tiny
  | insertion (lo : 2 ≤ items.length) (hi : items.length ≤ 20) : Result items .insertion
  | existingRun (wide : 20 < items.length) (ordered : ForwardSortOperands.existingRun items = true) :
      Result items .existingRun
  | quick {t} (wide : 20 < items.length) (unfinished : ForwardSortOperands.existingRun items = false)
      (valid : Valid items none (quickFuel items.length) t) : Result items (.quick t)

theorem Result.replayed {items sort} (result : Result items sort) :
    replay items = some sort := by
  cases result with
  | tiny short => simp [replay, short]
  | insertion lo hi => simp [replay, Nat.not_lt.mpr lo, hi]
  | existingRun wide ordered => simp [replay, show ¬ items.length < 2 by omega, Nat.not_le.mpr wide, ordered]
  | quick wide unfinished valid =>
    simp [replay, show ¬ items.length < 2 by omega, Nat.not_le.mpr wide, unfinished, valid.built]

theorem total (items : List Nat) : ∃ sort, replay items = some sort ∧ Result items sort := by
  suffices ∃ sort, Result items sort by
    obtain ⟨sort, valid⟩ := this
    exact ⟨sort, valid.replayed, valid⟩
  by_cases tiny : items.length < 2
  · exact ⟨_, .tiny tiny⟩
  by_cases small : items.length ≤ 20
  · exact ⟨_, .insertion (by omega) small⟩
  cases ordered : ForwardSortOperands.existingRun items
  · obtain ⟨t, _, valid⟩ := ForwardSortTree.total items none (quickFuel items.length)
    exact ⟨.quick t, .quick (by omega) ordered valid⟩
  · exact ⟨_, .existingRun (by omega) ordered⟩

def SortReplay.Widths (sort : SortReplay) (n : Nat) : Prop :=
  n < 2^61 ∧
    match sort with
    | .quick tree => tree.Widths n (quickFuel n)
    | _ => True

theorem Result.native {items sort} (result : Result items sort)
    (width : items.length < 2^61) (counter : quickFuel items.length ≤ 120) :
    sort.Widths items.length := by
  cases result with
  | tiny | insertion | existingRun => exact ⟨width, trivial⟩
  | quick wide unfinished valid => exact ⟨width, valid.native width counter⟩

/-- Keep the frames and the direct edge needed to turn the count of
simultaneous quicksort calls into logical allocation bytes. -/
structure QuickFrames (img : ForwardSortFrames.Image) where
  large : Frame
  quick : Frame
  largeFound : img.functions img.large = some large
  quickFound : img.functions img.quick = some quick
  edge : img.quick ∈ ForwardSortFrames.Image.withoutSelf img.large large

def quickFrames (img : ForwardSortFrames.Image) : Option (QuickFrames img) :=
  match largeFound : img.functions img.large, quickFound : img.functions img.quick with
  | some large, some quick =>
    if edge : img.quick ∈ ForwardSortFrames.Image.withoutSelf img.large large then
      some ⟨large, quick, largeFound, quickFound, edge⟩
    else none
  | _, _ => none

/-- This is the attained prefix consisting of the live sort entry, ipnsort
and quicksort frames. Other calls use the prior full slice bound. -/
def QuickFrames.prefix (frames : QuickFrames img) (entry : Frame) (copies : Nat) : Nat :=
  entry.bytes + (1 * frames.large.bytes + copies * frames.quick.bytes)

def SortReplay.Prefix (sort : SortReplay) (frames : QuickFrames img) (entry : Frame) (used : Nat) : Prop :=
  match sort with
  | .tiny => used = entry.bytes
  | .insertion =>
    ∃ insert, img.functions img.insertion = some insert ∧ used = entry.bytes + 1 * insert.bytes
  | .existingRun => used = entry.bytes + 1 * frames.large.bytes
  | .quick tree => used = frames.prefix entry tree.peak

theorem quick_cut {img : ForwardSortFrames.Image} {items : List Nat} {tree : Tree} {entry : Frame}
    (here : img.functions img.entry = some entry) (frames : QuickFrames img)
    (wide : 20 < items.length) (valid : Valid items none (quickFuel items.length) tree) :
    SliceCut img items.length (frames.prefix entry tree.peak) :=
  .large here wide (.call frames.largeFound .once frames.edge
    (.here frames.quickFound (.quick rfl valid.peak_cut)))

theorem prefix_cut {img : ForwardSortFrames.Image} {plan : Plan} {items : List Nat} {sort : SortReplay}
    (decoded : ForwardSortImage.getPlan img = some plan) (frames : QuickFrames img)
    (result : Result items sort) :
    ∃ entry used, img.functions img.entry = some entry ∧ SliceCut img items.length used ∧
      sort.Prefix frames entry used := by
  obtain ⟨entry, here, rest⟩ := Option.bind_eq_some_iff.mp decoded
  cases result with
  | tiny short => exact ⟨entry, _, here, .here here, rfl⟩
  | insertion lo hi =>
    obtain ⟨_, got, _⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨frame, found, _⟩ := Option.bind_eq_some_iff.mp got
    exact ⟨entry, _, here, .insertion here lo hi (.here found .once), frame, found, rfl⟩
  | existingRun wide ordered => exact ⟨entry, _, here, .large here wide (.here frames.largeFound .once), rfl⟩
  | quick wide unfinished valid => exact ⟨entry, _, here, quick_cut here frames wide valid, rfl⟩

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {img : ForwardSortFrames.Image} {plan : Plan}
  {llvm : String} {lim : Schema.Limits}

structure Covered (frames : QuickFrames img) (plan : Plan) (early : Bool) (a : Limit)
    (l : Launch) (p : Price) (st : Site p.graphs.query) : Prop where
  fits : SiteFits pin plan early a l p st
  replayed : ∃ sort, replay (raw st.labels) = some sort ∧
    Result (raw st.labels) sort ∧ sort.Widths (words st.labels) ∧
    ∃ entry used, img.functions img.entry = some entry ∧ SliceCut img (words st.labels) used ∧
      sort.Prefix frames entry used ∧
      callerCost a.fees + workerPrefix plan p.graphs.query + used ≤ a.stack ∧
      ∃ rows, ForwardRepresentativeStorage.groups p.graphs.query st.node.key = some rows ∧
        ∀ water ≤ (env pin l.route).cfg.cap.toNat,
          (carry early a l + WalkBudget.bill (JoinedBlocks.limit pin a l).fees
            (liveCells p.input st.active.store st.labels water
              ((backing st.labels 0).cut (refs (rows.map List.length))))) +
            (callerCost a.fees + workerPrefix plan p.graphs.query + used) < 2^64

theorem covered {st : Site p.graphs.query}
    (selected : ForwardSortPartitionImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (allowed : ForwardSortSliceAdmission.permits plan pin early a l p = true)
    (frames : QuickFrames img) (fit : SiteFits pin plan early a l p st) :
    Covered (pin := pin) frames plan early a l p st := by
  have image := (ForwardSortPartitionImage.slice_image selected).1
  have costs : ForwardSortImage.getPlan img = some plan := by
    simpa [ForwardSortSliceImage.decode, image] using decoded
  obtain ⟨sort, read, valid⟩ := total (raw st.labels)
  have width := valid.native (ForwardSortOperandAdmission.word_width fit) fit.quickCounter
  obtain ⟨entry, used, loaded, cut, value⟩ := prefix_cut costs frames valid
  exact ⟨fit, sort, read, valid, width, entry, used, loaded, cut, value,
    ForwardSortSliceAdmission.paid_sort_stack image decoded fit cut,
    ForwardSortSliceAdmission.joint_sort_width image decoded allowed fit cut⟩

def Walked (frames : QuickFrames img) (plan : Plan) (early : Bool) (a : Limit) (l : Launch)
    (p : Price) (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  ∃ trace : Clock.Trace, ∃ report : RustSearchDriver.Report p.graphs.query,
    ∃ start : RustSearchInit.State p.graphs.query,
      ∃ walk : RustSearchDriver.DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
        trace.clock start 0 report,
        pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
        ∃ xs, Sites walk xs ∧ ∀ st ∈ xs, Covered (pin := pin) frames plan early a l p st

theorem walked {pk : CommandTrace.Packet} (frames : QuickFrames img)
    (selected : ForwardSortPartitionImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (allowed : ForwardSortSliceAdmission.permits plan pin early a l p = true)
    (base : ForwardSortSliceAdmission.Walked pin plan early a l p pk) :
    Walked (pin := pin) frames plan early a l p pk := by
  obtain ⟨trace, report, start, walk, reply, clock, sites, reached, fits⟩ := base
  exact ⟨trace, report, start, walk, reply, clock, sites, reached,
    fun st found => covered selected decoded allowed frames (fits st found)⟩

def checkedFrames (mir llvm : String) : Bool :=
  (ForwardSortPartitionImage.image mir llvm).any (fun img => (quickFrames img).isSome)

def check {I S : Type} (program : IntegratedRoute.Program pg) (target llvm : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (clock : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) : Bool :=
  checkedFrames pin.mir llvm &&
    ForwardSortSliceAdmission.check program target llvm early a lim svc argv fs fmt io clock wire claim

theorem checked {I S : Type} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {target : String}
    {io : Emit.Service} {wire : ByteArray} {claim : Delivery.Seen} {clock : List ClockSites.Reading}
    (program : IntegratedRoute.Program pg)
    (ok : check program target llvm early a lim svc argv fs fmt io clock wire claim = true) :
    ∃ l p img plan pk, ∃ frames : QuickFrames img,
      ForwardSortPartitionImage.image pin.mir llvm = some img ∧ quickFrames img = some frames ∧
      ForwardSortSliceImage.decode pin.mir llvm = some plan ∧
      Ran pg lim l clock pk ∧ wire = pk.file ∧
      IntegratedRoute.delivered pin early l io pk = claim ∧ Walked (pin := pin) frames plan early a l p pk := by
  cases selected : ForwardSortPartitionImage.image pin.mir llvm with
  | none => simp [check, checkedFrames, selected] at ok
  | some img =>
    simp only [check, checkedFrames, selected, Option.any_some, Bool.and_eq_true] at ok
    obtain ⟨found, rest⟩ := ok
    obtain ⟨frames, loaded⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨l, p, plan, _, pk, prep, decoded, _, ran, bytes, delivery, _, sorted⟩ :=
      ForwardSortSliceAdmission.checked program rest
    obtain ⟨expected, _, same, _, _, paid⟩ := ForwardSortSliceAdmission.preflight_sound program prep
    cases Option.some.inj (same.symm.trans decoded)
    exact ⟨l, p, img, plan, pk, frames, rfl, loaded, decoded, ran, bytes, delivery,
      walked frames selected decoded paid sorted⟩

end RegexRel.SourceMatch.Resource.ForwardSortTreeAdmission
