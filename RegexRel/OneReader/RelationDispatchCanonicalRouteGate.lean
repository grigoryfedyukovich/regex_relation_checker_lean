import RegexRel.OneReader.RelationDispatchCanonicalPublicSpec

/-! Executable qualification of the unified canonical relation value
execution. These are capture gates, not a byte-memory proof or strict E9
closure. The separate E4-V release boundary may conjoin its own safe-Rust
route restrictions. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchValidatorService (ReplayChecks)
open MatchRelA4BaseReport (Runtime Value invocationRuntime)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RelationSearch (Services BoxReceipt BoxAdmissible)
open RustSearchMachine (ProductQuery)
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000

def relationReplayGate (img : Array String) : Bool :=
  NfaMatches.check img && NfaStart.check img && NfaStep.check img && NfaAccept.check img &&
    CharSets.checkContains img && NfaClosure.check img

theorem relationReplayChecks {img : Array String} (h : relationReplayGate img = true) : ReplayChecks img := by
  simp only [relationReplayGate,Bool.and_eq_true,and_assoc] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

def sharedCanonicalRelationGate (img : Array String) : Bool :=
  parseRefusalPromotions img && ParserOuter.errorLeafGate img && UnsupportedReport.check img &&
    BuildRefusal.gate img && ReportAssumptions.gate img && ReportBackendMetadata.gate img &&
    relationReplayGate img && BaseReport.refreshCapture.check img && Refresh.admitted Refresh.text

theorem sharedCanonicalRelationChecks {img : Array String}
    (h : sharedCanonicalRelationGate img = true) : CanonicalRelationSharedGates img := by
  simp only [sharedCanonicalRelationGate,Bool.and_eq_true,and_assoc] at h
  obtain ⟨promoted,leaves,unsupported,build,assumptions,metadata,replay,refresh,typed⟩ := h
  have md := ReportBackendMetadata.gates metadata
  exact ⟨⟨promoted,leaves,unsupported,assumptions,md⟩,⟨build,assumptions,md⟩,relationReplayChecks replay,refresh,typed⟩

def canonicalEmptyExecutionGate (img : Array String) : Bool :=
  sharedCanonicalRelationGate img && RelationFrontend.emptyPrefixCheck img && emptyPublicGate img &&
    singleImageGate img && singleReportGate img && emptyTrait.check img && emptyAutomata.check img &&
    RelationValidatorCaller.emptyTailCheck img

def canonicalBinaryExecutionGate (img : Array String) : Bool :=
  sharedCanonicalRelationGate img && RelationFrontend.binaryPrefixCheck img && binaryPublicGate img &&
    productImageGate img && productReportGate img && binaryTrait.check img && binaryAutomata.check img &&
    RelationValidatorCaller.binaryTailCheck img

theorem canonicalEmptyExecutionChecks {img : Array String}
    (h : canonicalEmptyExecutionGate img = true) : CanonicalEmptyGates img := by
  simp only [canonicalEmptyExecutionGate,Bool.and_eq_true,and_assoc] at h
  obtain ⟨shared,front,pub,worker,report,traitOk,implOk,tail⟩ := h
  exact ⟨sharedCanonicalRelationChecks shared,front,pub,worker,report,traitOk,implOk,tail⟩

theorem canonicalBinaryExecutionChecks {img : Array String}
    (h : canonicalBinaryExecutionGate img = true) : CanonicalBinaryGates img := by
  simp only [canonicalBinaryExecutionGate,Bool.and_eq_true,and_assoc] at h
  obtain ⟨shared,front,pub,worker,report,traitOk,implOk,tail⟩ := h
  exact ⟨sharedCanonicalRelationChecks shared,front,pub,worker,report,traitOk,implOk,tail⟩

def qualifiedCanonicalEmpty (img : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (svc : Services) (address elapsed : Nat)
    (plan : CanonicalRelationPlan) (s : Store) (pattern : String) (fuel : Nat) : Option Observation := do
  guard (canonicalEmptyExecutionGate img)
  runCanonicalEmpty img base cfg form r enc svc address elapsed plan s pattern fuel

def qualifiedCanonicalBinary (img : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (svc : Services) (address elapsed : Nat)
    (plan : CanonicalRelationPlan) (s : Store) (q : ProductQuery) (left right : String) (fuel : Nat) : Option Observation := do
  guard (canonicalBinaryExecutionGate img)
  runCanonicalBinary img base cfg form r enc svc address elapsed plan s q left right fuel

theorem qualifiedCanonicalEmpty_exact {img base cfg form r enc svc address elapsed plan s pattern fuel}
    (gate : canonicalEmptyExecutionGate img = true) :
    qualifiedCanonicalEmpty img base cfg form r enc svc address elapsed plan s pattern fuel =
      runCanonicalEmpty img base cfg form r enc svc address elapsed plan s pattern fuel := by
  simp [qualifiedCanonicalEmpty,gate,guard]

theorem qualifiedCanonicalBinary_exact {img base cfg form r enc svc address elapsed plan s q left right fuel}
    (gate : canonicalBinaryExecutionGate img = true) :
    qualifiedCanonicalBinary img base cfg form r enc svc address elapsed plan s q left right fuel =
      runCanonicalBinary img base cfg form r enc svc address elapsed plan s q left right fuel := by
  simp [qualifiedCanonicalBinary,gate,guard]

theorem qualifiedCanonicalEmpty_denied {img base cfg form r enc svc address elapsed plan s pattern fuel}
    (gate : canonicalEmptyExecutionGate img = false) :
    qualifiedCanonicalEmpty img base cfg form r enc svc address elapsed plan s pattern fuel = none := by
  simp [qualifiedCanonicalEmpty,gate,guard]

theorem qualifiedCanonicalBinary_denied {img base cfg form r enc svc address elapsed plan s q left right fuel}
    (gate : canonicalBinaryExecutionGate img = false) :
    qualifiedCanonicalBinary img base cfg form r enc svc address elapsed plan s q left right fuel = none := by
  simp [qualifiedCanonicalBinary,gate,guard]

/-- Actual supplied E3 receipt data only. Evaluator reconstruction fuel
is computed from the canonical cap; the checked representative service
always replaces the initially refusing placeholder. -/
structure CanonicalRelationReceipts where
  now : Nat → Nat
  box : BoxReceipt
  alphabetAddress : Nat

def CanonicalRelationReceipts.services (x : CanonicalRelationReceipts) (cfg : NativeConfig) : Services :=
  ⟨x.now,some x.box,4*cfg.cap.toNat+4,fun _ => none⟩

structure CanonicalRelationReceipts.Valid (x : CanonicalRelationReceipts) : Prop where
  addressOK : RelationAlphabet.AddressOK x.alphabetAddress
  box : BoxAdmissible x.box
  clock : ∀ i, x.now i ≤ x.now (i+1)

theorem canonicalReceiptServices {x : CanonicalRelationReceipts} (h : x.Valid) (cfg : NativeConfig) :
    CanonicalRelationServices (x.services cfg) x.alphabetAddress cfg :=
  ⟨h.addressOK,⟨x.box,rfl,h.box⟩,h.clock,Nat.le_refl _⟩

def CanonicalRelationReceipts.Width (x : CanonicalRelationReceipts) (parse build elapsed : Nat) : Prop :=
  ∀ i, parse+build+(x.now i-x.now 0)/1000000+
    (x.now (i+2)-x.now (i+1))/1000000+elapsed < 2^128

theorem canonicalReceiptWidth {x : CanonicalRelationReceipts} {parse build elapsed : Nat}
    (h : x.Width parse build elapsed) (cfg : NativeConfig) :
    CanonicalRelationWidth (x.services cfg) parse build elapsed := h

end RegexRel.OneReader.RelationDispatch
