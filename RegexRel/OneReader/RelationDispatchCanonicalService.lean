import RegexRel.OneReader.RelationDispatchCanonicalBounds
import RegexRel.OneReader.RelationDispatchSingleConfigLink
import RegexRel.OneReader.ReportAssumptionsNative

/-! Shared admission for the release-facing canonical relation route.
The service envelope is independent of graph/result; all machine
counter bounds follow from canonical sizing and actual source builds. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa)
open RustSearchMachine (ProductQuery Query)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open SourceMatch.Trust
open SourceMatch.Size (required)
open MatchRelA4BaseReport (Runtime Value)
open RelationOutcomeCaller (ReportInputs)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport)
open SourceRelation.Checked
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

/-- Dummy graph for the image-only capture gate: no graph data is examined
by any of the gate's checks. This is not an execution input. -/
def gateGraph : Nfa := ⟨[],0,0⟩

def productImageGate (img : Array String) : Bool :=
  workerValueGate img (.product .overlap gateGraph gateGraph)

def singleImageGate (img : Array String) : Bool := workerValueGate img (.single gateGraph)

def productReportGate (img : Array String) : Bool :=
  RelationOutcome.admitted img (.product .overlap gateGraph gateGraph)

def singleReportGate (img : Array String) : Bool := RelationOutcome.admitted img (.single gateGraph)

theorem product_worker_gate {img : Array String} (h : productImageGate img = true)
    (q : ProductQuery) (l r : Nfa) : workerValueGate img (.product q l r) = true := h

theorem single_worker_gate {img : Array String} (h : singleImageGate img = true)
    (g : Nfa) : workerValueGate img (.single g) = true := h

theorem product_report_gate {img : Array String} (h : productReportGate img = true)
    (q : ProductQuery) (l r : Nfa) : RelationOutcome.admitted img (.product q l r) = true := h

theorem single_report_gate {img : Array String} (h : singleReportGate img = true)
    (g : Nfa) : RelationOutcome.admitted img (.single g) = true := h

/-- E3 allocation and clock receipts plus sufficient evaluator fuel.
The cap comes from the outer native config; budget subtraction does not
change it. No code-return assumption or graph-specific number is present. -/
structure CanonicalRelationServices (svc : Services) (address : Nat) (cfg : NativeConfig) : Prop where
  addressOK : RelationAlphabet.AddressOK address
  box : ∃ b, svc.box = some b ∧ BoxAdmissible b
  monotone : ∀ i, svc.now i ≤ svc.now (i+1)
  reconstruct : 4*cfg.cap.toNat+4 ≤ svc.reconstructFuel

theorem product_canonical_admitted {img : Array String} {cfg worker : NativeConfig} {texts : List String}
    {left right : String} {lt rt : Parsed} {ln rn build : Nat} {lg rg : Nfa}
    {svc : Services} {address : Nat} (q : ProductQuery)
    (gate : productImageGate img = true) (scope : SourceMatch.Scope.Canonical cfg texts)
    (e3 : CanonicalRelationServices svc address cfg)
    (lp : SourceMatch.Guarded.parse cfg left = .ok lt) (rp : SourceMatch.Guarded.parse cfg right = .ok rt)
    (ls : required lt.expr cfg.cap.toNat = .ok ln) (rs : required rt.expr cfg.cap.toNat = .ok rn)
    (lb : SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg)
    (rb : SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ProductWorkerAdmitted img q lg rg svc address worker := by
  obtain ⟨g,b,a⟩ := workerValue_product_gates (product_worker_gate gate q lg rg)
  have cap := (SourceMatch.Guarded.remaining_some funded).2.2.1
  exact ⟨g,b,a,e3.addressOK,by rw [cap]; exact scope.cap.1,e3.box,e3.monotone,
    canonical_product_counter q scope.cap.2 lp rp ls rs lb rb funded,by rw [cap]; exact e3.reconstruct⟩

theorem single_canonical_admitted {img : Array String} {cfg worker : NativeConfig} {texts : List String}
    {pattern : String} {tree : Parsed} {n build : Nat} {g : Nfa}
    {svc : Services} {address : Nat}
    (gate : singleImageGate img = true) (scope : SourceMatch.Scope.Canonical cfg texts)
    (e3 : CanonicalRelationServices svc address cfg)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    SingleWorkerAdmitted img g svc address worker := by
  have cap := (SourceMatch.Guarded.remaining_some funded).2.2.1
  exact ⟨single_worker_gate gate g,e3.addressOK,by rw [cap]; exact scope.cap.1,e3.box,e3.monotone,
    canonical_single_counter scope.cap.2 parsed sized built funded,by rw [cap]; exact e3.reconstruct⟩

/-- One common E3 width contract on clock observations. On a found
branch there are three final clock reads; stopped branches use only one.
Thus this bound suffices before observing a search result, for both. -/
def CanonicalRelationWidth (svc : Services) (parse build elapsed : Nat) : Prop :=
  ∀ i, parse+build+(svc.now i-svc.now 0)/1000000+
    (svc.now (i+2)-svc.now (i+1))/1000000+elapsed < 2^128

theorem canonical_product_timing_fit {q : ProductQuery} {l r : Nfa}
    {svc : Services} {parse build elapsed : Nat}
    (width : CanonicalRelationWidth svc parse build elapsed) (report : Report (.product q l r)) :
    Refresh.total parse build (productCallerTimes svc report parse build).backend
      (productCallerTimes svc report parse build).extract elapsed 0 < 2^128 := by
  have bound := width (report.after.observations+1)
  unfold productCallerTimes productDriverPhases
  split <;> simp only [productFoundPhases,stoppedPhases,Refresh.total,MatchJSON.sum,Nat.add_zero] <;> omega

theorem canonical_single_timing_fit {g : Nfa}
    {svc : Services} {parse build elapsed : Nat}
    (width : CanonicalRelationWidth svc parse build elapsed) (report : Report (.single g)) :
    Refresh.total parse build (singleCallerTimes svc report parse build).backend
      (singleCallerTimes svc report parse build).extract elapsed 0 < 2^128 := by
  have bound := width (report.after.observations+1)
  unfold singleCallerTimes singleDriverPhases
  split <;> simp only [productFoundPhases,stoppedPhases,Refresh.total,MatchJSON.sum,Nat.add_zero] <;> omega

theorem report_inputs_of_width {r : Runtime} {enc : Value → Val} {cfg : NativeConfig}
    {out : BackendReport} {times : MatchJSON.Phases} {elapsed : Nat}
    (metadata : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (fit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    ReportInputs r enc cfg out times := by
  simp only [Refresh.total,MatchJSON.sum,Nat.add_zero] at fit
  refine ⟨metadata,ReportAssumptionsAdapter.native_word_fit cfg,runtime,?_,?_⟩
  · change times.parse < 2^128 ∧ times.build < 2^128 ∧ times.backend < 2^128 ∧ times.extract < 2^128
    omega
  · unfold AuxRoute.baseTotal
    omega

end RegexRel.OneReader.RelationDispatch
