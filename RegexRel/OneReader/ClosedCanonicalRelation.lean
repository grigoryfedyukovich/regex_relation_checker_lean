import RegexRel.OneReader.ClosedFive
import RegexRel.OneReader.RelationDispatchCanonicalNative

/-! Canonical relation plans, budgets, tags and public answers come
from the all-branch source theorems. The remaining first-party condition
is forward child realization at the computed reference packets. -/
namespace RegexRel.OneReader.ClosedRegistry
open RelationDispatch
open MatchRelA4BaseReport (Value invocationRuntime)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (minimalBase)
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def relationReference (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (enc : Value → Val) (receipts : CanonicalRelationReceipts) (elapsed : Nat)
    (plan : CanonicalRelationPlan) :=
  canonicalRelationWorld minimalBase img cfg form plan.frontend plan.times
    (RelationAlphabet.checkedServices img receipts.alphabetAddress (receipts.services cfg))
    plan.workerFuel (invocationRuntime cfg.settings .automata .forward) enc elapsed
    plan.binaryFuel plan.emptyFuel

theorem canonical_empty {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : canonicalEmptyExecutionGate img = true) (typed : Portal.empty.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (extra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, EmptyPublicSpec cfg r enc svc parse build elapsed s pattern obs ∧
      ∀ (k d : Nat) (services : Services),
        let a := Invocation.mk ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s) (form.packet cfg) (.empty pattern)
        let w := relationReference img cfg form enc receipts elapsed plan
        a.accept cli candidate = true ∧
        (a.completeOnChildren w → a.Agrees w RelationDispatch.observe obs) := by
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_native_empty_complete gate texts scope pattern
    member form s enc absent strings receipts valid extra parse build elapsed width
  refine ⟨plan,fuel,obs,spec,?_⟩
  intro k d services
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,typed⟩,?_⟩
  intro children
  have success := ran k
  rw [qualifiedCanonicalEmpty_exact gate] at success
  exact Invocation.empty_public (relationReference img cfg form enc receipts elapsed plan)
    ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s) (form.packet cfg) pattern
    (canonicalEmptyExecutionChecks gate).publicEntry typed children success

def productCommand (l r : String) : ProductQuery → Command
  | .overlap => .overlap l r
  | .inclusion => .inclusion l r
  | .equivalence => .equivalence l r

theorem canonical_binary {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : canonicalBinaryExecutionGate img = true) (typed : Portal.binary.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (lextra rextra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, BinaryPublicSpec cfg r enc svc parse build elapsed s q left right obs ∧
      ∀ (k d : Nat) (services : Services),
        let a := Invocation.mk ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s) (form.packet cfg)
          (productCommand left right q)
        let w := relationReference img cfg form enc receipts elapsed plan
        a.accept cli candidate = true ∧
        (a.completeOnChildren w → a.Agrees w RelationDispatch.observe obs) := by
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_native_binary_complete gate texts scope q left
    right lm rm form s enc absent strings receipts valid lextra rextra parse build elapsed width
  refine ⟨plan,fuel,obs,spec,?_⟩
  intro k d services
  have proof : (productCommand left right q).portal.checked img = true := by cases q <;> exact typed
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,proof⟩,?_⟩
  intro children
  have success := ran k
  rw [qualifiedCanonicalBinary_exact gate] at success
  let w := relationReference img cfg form enc receipts elapsed plan
  have tags : w.tagNumber = RelationFrontend.tagNumber := rfl
  have old := (canonicalBinaryExecutionChecks gate).publicEntry
  cases q with
  | overlap =>
    exact Invocation.overlap_public w ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s)
      (form.packet cfg) left right old tags typed children success
  | inclusion =>
    exact Invocation.includes_public w ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s)
      (form.packet cfg) left right old tags typed children success
  | equivalence =>
    exact Invocation.equivalent_public w ⟨pin,img,fuel+k,services,none⟩ d (refusalSeed s)
      (form.packet cfg) left right old tags typed children success

end RegexRel.OneReader.ClosedRegistry
