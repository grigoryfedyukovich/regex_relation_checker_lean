import RegexRel.OneReader.RelationDispatchRefusalWorldJoin
import RegexRel.OneReader.RelationDispatchProductCanonicalAdmitted
import RegexRel.OneReader.RelationDispatchSingleCanonicalAdmitted
import RegexRel.OneReader.RelationDispatchEmptyBuildRefusal

/-! Release-facing, independent all-branch specification and execution
plans. Parser, sizing and remaining-budget alternatives are computed
from their source models, not from the interpreter's answer. The funded
branch requires the independently executed source search and old semantic
result, plus exact report payload and successful independent validation. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RelationSearch (Services tightSide productObservation singleObservation)
open MatchJSON (Phases)
open RelationFrontend (FrontendPlan emptyPrefixCheck binaryPrefixCheck)
open TimedWorker (graphReserve)
open RustNfaArena (Nfa NfaWF interpret)
open RustSearchMachine (ProductQuery)
open RustSearchDriver (Report)
open RustNfaBackend (project relationLanguage foundVerdict SoundReport)
open RegexAbsenceCertificate (Prepared)
open SourceMatch.Size (required)
open SourceMatch.Trust
open RelationValidatorCaller (callerJournal validationJournal reportJournal workerJournal record)
open MatchValidatorService (ReplayChecks)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

structure CanonicalRelationPlan where
  frontend : FrontendPlan
  times : Phases
  workerFuel : Nat
  binaryFuel : Nat
  emptyFuel : Nat

def earlyRelationPlan (plan : FrontendPlan) (parse build : Nat) : CanonicalRelationPlan :=
  ⟨plan,⟨parse,build,0,0,0⟩,0,0,0⟩

def runCanonicalEmpty (img : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (svc : Services) (address elapsed : Nat)
    (plan : CanonicalRelationPlan) (s : Store) (pattern : String) (fuel : Nat) : Option Observation :=
  runEmptyPublic img (canonicalRelationWorld base img cfg form plan.frontend plan.times
    (RelationAlphabet.checkedServices img address svc) plan.workerFuel r enc elapsed plan.binaryFuel plan.emptyFuel)
    (refusalSeed s) (.str pattern) (form.packet cfg) fuel

def runCanonicalBinary (img : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (svc : Services) (address elapsed : Nat)
    (plan : CanonicalRelationPlan) (s : Store) (q : ProductQuery) (left right : String) (fuel : Nat) : Option Observation :=
  runBinaryPublic img (canonicalRelationWorld base img cfg form plan.frontend plan.times
    (RelationAlphabet.checkedServices img address svc) plan.workerFuel r enc elapsed plan.binaryFuel plan.emptyFuel)
    (refusalSeed s) (RelationValidator.queryValue q) (.str left) (.str right) (form.packet cfg) fuel

structure CanonicalRelationSharedGates (img : Array String) : Prop where
  parserRefusal : ParserRefusalGates img
  buildRefusal : BuildRefusalGates img
  replay : ReplayChecks img
  refresh : BaseReport.refreshCapture.check img = true
  typed : Refresh.admitted Refresh.text = true

structure CanonicalEmptyGates (img : Array String) : Prop extends CanonicalRelationSharedGates img where
  frontGate : emptyPrefixCheck img = true
  publicEntry : emptyPublicGate img = true
  worker : singleImageGate img = true
  report : singleReportGate img = true
  trait : emptyTrait.check img = true
  impl : emptyAutomata.check img = true
  tail : RelationValidatorCaller.emptyTailCheck img = true

structure CanonicalBinaryGates (img : Array String) : Prop extends CanonicalRelationSharedGates img where
  frontGate : binaryPrefixCheck img = true
  publicEntry : binaryPublicGate img = true
  worker : productImageGate img = true
  report : productReportGate img = true
  trait : binaryTrait.check img = true
  impl : binaryAutomata.check img = true
  tail : RelationValidatorCaller.binaryTailCheck img = true

def parserObs (s : Store) (o : Observation) (result drops : Val) : Prop :=
  o.result = result ∧ o.callerDrops = drops ∧ o.validationDrops = s validationJournal ∧
  o.reportDrops = s reportJournal ∧ o.worker = s workerJournal

def buildObs (s : Store) (o : Observation) (result drops log : Val) : Prop :=
  o.result = .node "Ok" [result] ∧ o.callerDrops = drops ∧ o.validationDrops = s validationJournal ∧
  o.reportDrops = log ∧ o.worker = s workerJournal

def EmptyPublicSpec (cfg : NativeConfig) (r : Runtime) (enc : Value → Val)
    (svc : Services) (parse build elapsed : Nat) (s : Store) (pattern : String) (obs : Observation) : Prop :=
  match SourceMatch.Guarded.parse cfg pattern with
  | .error e => parserObs s obs (parseRefusalExpected r enc (.node "Empty" []) "regex" cfg parse e) (s callerJournal)
  | .ok tree =>
    match required tree.expr cfg.cap.toNat with
    | .error why => buildObs s obs
        (buildRefusalResult r enc (.node "Empty" []) "regex" cfg (MatchSizeRefusal.kindOf why) 0 none parse 0)
        (record (s callerJournal) 5 (ParserGroup.modelValue tree.expr)) (BuildRefusal.expectedLog r enc)
    | .ok n =>
      match SourceMatch.Guarded.remaining cfg build with
      | none => ∃ g, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
          buildObs s obs (buildRefusalResult r enc (.node "Empty" []) "regex" cfg .timeout n none parse build)
            (record (record (s callerJournal) 36 (BuilderEntry.encodeNfa g)) 5 (ParserGroup.modelValue tree.expr))
            (BuildRefusal.expectedLog r enc)
      | some worker =>
        ∃ g, ∃ wf : NfaWF (graphReserve g) g, ∃ report : Report (.single g),
          SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧ g.states.length = n ∧
          SourceRelation.Search.run (query:=.single g) (tightSide g wf) worker.cap.toNat
            (worker.deadline.toNat*1000000) (singleObservation svc) = some report ∧
          let out := project (tightSide g wf) report
          let prepared : Prepared := ⟨.single g,tightSide g wf⟩
          let times := singleCallerTimes svc report parse build
          RelationModel.Complete cfg.policy (.empty pattern) prepared worker.cap.toNat
            (worker.deadline.toNat*1000000) (singleObservation svc) out ∧
          SourceRelation.Validation.validate (query:=.single g) (tightSide g wf) out = .ok out ∧
          ∃ fits : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128,
            obs.result = .node "Ok" [emptyPublicPayload (.empty pattern) cfg.settings prepared out times elapsed fits]

def BinaryPublicSpec (cfg : NativeConfig) (r : Runtime) (enc : Value → Val)
    (svc : Services) (parse build elapsed : Nat) (s : Store) (q : ProductQuery) (left right : String) (obs : Observation) : Prop :=
  let qv := RelationValidator.queryValue q
  match SourceMatch.Guarded.parse cfg left with
  | .error e => parserObs s obs (parseRefusalExpected r enc qv "left" cfg parse e) (s callerJournal)
  | .ok lt =>
    match SourceMatch.Guarded.parse cfg right with
    | .error e => parserObs s obs (parseRefusalExpected r enc qv "right" cfg parse e)
        (record (s callerJournal) 19 (ParserGroup.modelValue lt.expr))
    | .ok rt =>
      let astDrops := record (record (s callerJournal) 34 (ParserGroup.modelValue rt.expr)) 19 (ParserGroup.modelValue lt.expr)
      match required lt.expr cfg.cap.toNat with
      | .error why => buildObs s obs
          (buildRefusalResult r enc qv "left" cfg (MatchSizeRefusal.kindOf why) 0 none parse 0)
          astDrops (BuildRefusal.expectedLog r enc)
      | .ok ln =>
        match required rt.expr cfg.cap.toNat with
        | .error why => buildObs s obs
            (buildRefusalResult r enc qv "right" cfg (MatchSizeRefusal.kindOf why) ln none parse 0)
            astDrops (BuildRefusal.expectedLog r enc)
        | .ok rn =>
          match SourceMatch.Guarded.remaining cfg build with
          | none => ∃ lg rg, SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg ∧ SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg ∧
              buildObs s obs (buildRefusalResult r enc qv "right" cfg .timeout ln (some rn) parse build)
                (record (record (record (record (s callerJournal) 76 (BuilderEntry.encodeNfa rg)) 74 (BuilderEntry.encodeNfa lg))
                  34 (ParserGroup.modelValue rt.expr)) 19 (ParserGroup.modelValue lt.expr)) (BuildRefusal.expectedLog r enc)
          | some worker =>
            ∃ lg rg, ∃ lw : NfaWF (graphReserve lg) lg, ∃ rw : NfaWF (graphReserve rg) rg,
            ∃ report : Report (.product q lg rg),
              SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg ∧ SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg ∧
              lg.states.length = ln ∧ rg.states.length = rn ∧
              SourceRelation.Search.run (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw)
                worker.cap.toNat (worker.deadline.toNat*1000000) (productObservation svc) = some report ∧
              let out := project (tightSide lg lw,tightSide rg rw) report
              let prepared : Prepared := ⟨.product q lg rg,(tightSide lg lw,tightSide rg rw)⟩
              let times := productCallerTimes svc report parse build
              (∀ word, word ∈ (interpret lg lw).toMathlib.accepts ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy left.toList) ∧
              (∀ word, word ∈ (interpret rg rw).toMathlib.accepts ↔ word ∈ RegexSourceLanguage.PatternLanguage cfg.policy right.toList) ∧
              SoundReport (relationLanguage q (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
                (RegexSourceLanguage.PatternLanguage cfg.policy right.toList)) (foundVerdict (.product q lg rg)) out ∧
              SourceRelation.Validation.validate (query:=.product q lg rg) (tightSide lg lw,tightSide rg rw) out = .ok out ∧
              ∃ fits : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128,
                ∃ payload, productPublicPayload (.pair q left right) cfg.settings prepared out times elapsed fits = some payload ∧
                  obs.result = .node "Ok" [payload]

end RegexRel.OneReader.RelationDispatch
