import RegexRel.OneReader.RelationDispatchSingleWorkerExact
namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustSearchMachine (Query)
set_option maxHeartbeats 1200000

/-- Separate strengthened gate; the historical worker is unchanged. -/
def workerValueGate (img : Array String) (q : Query) : Bool :=
  RelationSearch.gate img q && (kind q).body.check img &&
    RelationAlphabet.representativeGate img &&
    match q with
    | .single _ => singleLanguageGate img
    | .product .. => true

def workerValueRun (img : Array String) (svc : Services) (address fuel : Nat) (q : Query)
    (cfg : Val) : Option (Val × Val) := do
  guard (workerValueGate img q)
  workerRun img (RelationAlphabet.checkedServices img address svc) fuel q cfg

theorem workerValueRun_exact {img svc address fuel q cfg} (gate : workerValueGate img q = true) :
    workerValueRun img svc address fuel q cfg =
      workerRun img (RelationAlphabet.checkedServices img address svc) fuel q cfg := by
  simp [workerValueRun,gate,guard]

theorem workerValueRun_denied {img svc address fuel q cfg} (gate : workerValueGate img q = false) :
    workerValueRun img svc address fuel q cfg = none := by simp [workerValueRun,gate,guard]

theorem workerValue_single_gates {img g} (gate : workerValueGate img (.single g) = true) :
    RelationSearch.gate img (.single g) = true ∧
    RelationSearchCapture.Kind.single.body.check img = true ∧
    RelationAlphabet.representativeGate img = true ∧ singleLanguageGate img = true := by
  simp only [workerValueGate,Bool.and_eq_true,kind] at gate
  exact ⟨gate.1.1.1,gate.1.1.2,gate.1.2,gate.2⟩

theorem workerValue_product_gates {img q l r} (gate : workerValueGate img (.product q l r) = true) :
    RelationSearch.gate img (.product q l r) = true ∧
    RelationSearchCapture.Kind.product.body.check img = true ∧
    RelationAlphabet.representativeGate img = true := by
  simp only [workerValueGate,Bool.and_eq_true,kind] at gate
  exact ⟨gate.1.1.1,gate.1.1.2,gate.1.2⟩

theorem workerValue_single_language_denied {img svc address fuel g cfg}
    (bad : singleLanguageGate img = false) :
    workerValueRun img svc address fuel (.single g) cfg = none := by
  apply workerValueRun_denied
  simp [workerValueGate,bad]

end RegexRel.OneReader.RelationDispatch
