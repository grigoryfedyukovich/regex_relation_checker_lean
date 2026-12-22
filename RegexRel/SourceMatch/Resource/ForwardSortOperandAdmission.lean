module

public import RegexRel.SourceMatch.Resource.ForwardSortOperands
public import RegexRel.SourceMatch.Resource.ForwardSortPartitionImage

/-! Bind the operand-derived sort cuts to reached relation-worker slices
and to the joined receipt budget. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission

open SourceRelation SourceRelation.Checked RelationEvidence
open ForwardSortBranch (Tip Measured)
open ForwardSortFrames (Image)
open ForwardSortImage (Plan)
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

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {img : ForwardSortFrames.Image} {plan : Plan}
  {llvm : String} {lim : Schema.Limits} {st : Site p.graphs.query}

def site (img : ForwardSortFrames.Image) (st : Site q) (tip : Tip) (dirs : List ForwardSortOperands.Direction) :
    Option (Measured img (words st.labels)) :=
  ForwardSortOperands.measure img (raw st.labels) tip dirs

theorem word_width (fit : SiteFits pin plan early a l p st) :
    (raw st.labels).length < 2^61 := by
  have init := (ReserveTrace.vector_history 2 (words st.labels)).2
  have backing := fit.backingWidth
  unfold words at init backing
  omega

theorem reached_partition (fit : SiteFits pin plan early a l p st)
    (wide : 32 < words st.labels) :
    ∃ cut, ForwardSortOperands.split (raw st.labels) none = some cut ∧
      4 * (cut.cut.index + 1) < 2^63 ∧
      (BitVec.ofNat 64 (words st.labels) - BitVec.ofNat 64 (cut.cut.index + 1)).toNat =
        words st.labels - (cut.cut.index + 1) := by
  obtain ⟨cut, computed⟩ := ForwardSortOperands.split_total (items := raw st.labels)
    (by change 32 < (raw st.labels).length at wide; omega) none
  exact ⟨cut, computed, ForwardSortOperands.index_width computed (word_width fit)⟩

theorem paid (selected : ForwardSortPartitionImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (fit : SiteFits pin plan early a l p st)
    {tip : Tip} {dirs : List ForwardSortOperands.Direction} {read : Measured img (words st.labels)}
    (_used : site img st tip dirs = some read) :
    callerCost a.fees + workerPrefix plan p.graphs.query + read.used ≤ a.stack :=
  ForwardSortSliceAdmission.paid_sort_stack
    (ForwardSortPartitionImage.slice_image selected).1 decoded fit read.cut

theorem joint_paid (selected : ForwardSortPartitionImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (allowed : ForwardSortSliceAdmission.permits plan pin early a l p = true)
    (fit : SiteFits pin plan early a l p st)
    {tip : Tip} {dirs : List ForwardSortOperands.Direction} {read : Measured img (words st.labels)}
    (_used : site img st tip dirs = some read) :
    ∃ rows, ForwardRepresentativeStorage.groups p.graphs.query st.node.key = some rows ∧
      ∀ water ≤ (env pin l.route).cfg.cap.toNat,
        (carry early a l + WalkBudget.bill (JoinedBlocks.limit pin a l).fees
          (liveCells p.input st.active.store st.labels water
            ((backing st.labels 0).cut (refs (rows.map List.length))))) +
          (callerCost a.fees + workerPrefix plan p.graphs.query + read.used) < 2^64 :=
  ForwardSortSliceAdmission.joint_sort_width
    (ForwardSortPartitionImage.slice_image selected).1 decoded allowed fit read.cut

/-- Keeping the launch, checked image and price fixed gives the exact
logical heap and stack admission rectangle in the signed domain. -/
theorem thresholds (admitted : ForwardSortSliceAdmission.permits plan pin early a l p = true)
    (heap stack : Nat) :
    ForwardSortSliceAdmission.permits plan pin early {a with heap, stack} l p = true ↔
      JoinedBlocks.heapNeed pin early a l p ≤ heap ∧ heap < 2^63 ∧
        ForwardSortSliceAdmission.stackNeed plan a l p ≤ stack ∧ stack < 2^63 := by
  have base := JoinedBlocks.permits_iff.mp (ForwardSortSliceAdmission.permits_iff.mp admitted).1
  have heapSame : JoinedBlocks.heapNeed pin early {a with heap, stack} l p =
      JoinedBlocks.heapNeed pin early a l p := rfl
  have stackSame : ForwardSortSliceAdmission.stackNeed plan {a with heap, stack} l p =
      ForwardSortSliceAdmission.stackNeed plan a l p := rfl
  have callerSame : MeteredRoute.stackNeed {a with heap, stack} l = MeteredRoute.stackNeed a l := rfl
  have callerLe : MeteredRoute.stackNeed a l ≤ ForwardSortSliceAdmission.stackNeed plan a l p :=
    le_max_left _ _
  rw [ForwardSortSliceAdmission.permits_iff, JoinedBlocks.permits_iff, heapSame, stackSame, callerSame]
  exact ⟨fun ⟨h, s⟩ => ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, s, h.2.2.2.2.2.2.2.2⟩,
    fun ⟨h, hw, s, sw⟩ =>
      ⟨⟨base.1, base.2.1, base.2.2.1, base.2.2.2.1, base.2.2.2.2.1,
        h, hw, callerLe.trans s, sw⟩, s⟩⟩

def check {I S : Type} (program : IntegratedRoute.Program pg) (target llvm : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (clock : List ClockSites.Reading) (wire : ByteArray) (claim : Delivery.Seen) : Bool :=
  (ForwardSortPartitionImage.image pin.mir llvm).isSome &&
    ForwardSortSliceAdmission.check program target llvm early a lim svc argv fs fmt io clock wire claim

def Walked (img : ForwardSortFrames.Image) (plan : Plan) (early : Bool) (a : Limit) (l : Launch)
    (p : Price) (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  ∃ trace : Clock.Trace, ∃ report : RustSearchDriver.Report p.graphs.query,
    ∃ start : RustSearchInit.State p.graphs.query,
      ∃ walk : RustSearchDriver.DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
        trace.clock start 0 report,
        pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
        ∃ xs, Sites walk xs ∧ ∀ st ∈ xs,
          SiteFits pin plan early a l p st ∧
            ∀ tip dirs read, site img st tip dirs = some read →
              callerCost a.fees + workerPrefix plan p.graphs.query + read.used ≤ a.stack

theorem walked {pk : CommandTrace.Packet}
    (selected : ForwardSortPartitionImage.image pin.mir llvm = some img)
    (decoded : ForwardSortSliceImage.decode pin.mir llvm = some plan)
    (base : ForwardSortSliceAdmission.Walked pin plan early a l p pk) :
    Walked (pin := pin) img plan early a l p pk := by
  obtain ⟨trace, report, start, walk, reply, clock, sites, reached, fits⟩ := base
  exact ⟨trace, report, start, walk, reply, clock, sites, reached,
    fun st present => ⟨fits st present, fun _ _ _ read => paid selected decoded (fits st present) read⟩⟩

theorem checked {I S : Type} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {target : String}
    {io : Emit.Service} {wire : ByteArray} {claim : Delivery.Seen} {clock : List ClockSites.Reading}
    (program : IntegratedRoute.Program pg)
    (ok : check program target llvm early a lim svc argv fs fmt io clock wire claim = true) :
    ∃ l p img plan pk, ForwardSortPartitionImage.image pin.mir llvm = some img ∧
      ForwardSortSliceImage.decode pin.mir llvm = some plan ∧
      Ran pg lim l clock pk ∧ wire = pk.file ∧
      IntegratedRoute.delivered pin early l io pk = claim ∧ Walked (pin := pin) img plan early a l p pk := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨image, rest⟩ := ok
  obtain ⟨img, selected⟩ := Option.isSome_iff_exists.mp image
  obtain ⟨l, p, plan, _, pk, _, decoded, _, ran, bytes, delivery, _, sorted⟩ :=
    ForwardSortSliceAdmission.checked program rest
  exact ⟨l, p, img, plan, pk, selected, decoded, ran, bytes, delivery, walked selected decoded sorted⟩

end RegexRel.SourceMatch.Resource.ForwardSortOperandAdmission
