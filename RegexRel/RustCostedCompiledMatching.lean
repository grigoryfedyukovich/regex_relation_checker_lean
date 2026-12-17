module

public import RegexRel.RustCostedAcceptance
public import RegexRel.RustNfaLabelBudget

@[expose] public section

namespace RegexRel.RustCostedCompiledMatching

open RustAstAdapter (Expr)
open RustNfaArena (Resources Nfa Arena State edgeCount interpret)
open RustNfaCompile (BuildEnvelope SourceAdmissible fromExpr stateCost edgeCost)
open RustNfaLabelBudget (Covers)
open RustCostedExecution (Metered)
open RustCostedWord (letterBudget)
open RustCostedAcceptance (matchesCost admitted_matching_cost)

def compiledMatch (resources : Resources) (source : Expr) (word : List Scalar) :
    Option (Metered (Option Bool)) :=
  (fromExpr resources source).map (fun graph => matchesCost graph resources.stateSlots word)

def matchingBudget (states edges width length : Nat) : Nat :=
  (2*states+2+states*(2+edges)) + length*letterBudget states edges width edges + (2*states+2)

theorem row_lengths_fit_edge_budget (arena : Arena) (row : State) (present : row ∈ arena) :
    row.epsilon.length + row.transitions.length ≤ edgeCount arena := by
  induction arena with
  | nil => cases present
  | cons first rest ih =>
    simp only [edgeCount,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp present with rfl | later
    · omega
    · have remaining := ih later
      change row.epsilon.length + row.transitions.length ≤ _ at remaining
      unfold edgeCount at remaining
      omega

/-- The compiled matcher decides the input expression's language.
The work bound covers matching after compilation and uses the
compiler's planned state and edge counts and the source label width. -/
theorem admitted_compiled_match_contract (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (word : List Scalar) :
    ∃ result answer, compiledMatch resources source word = some result ∧
      result.result = some answer ∧ (answer = true ↔ word ∈ source.denote) ∧
      result.work ≤ matchingBudget (stateCost resources.wordMax source)
        (edgeCost resources.wordMax source) width word.length := by
  obtain ⟨graph,built,wf,states,edges,language⟩ := RustNfaCompile.from_expr_contract resources source admitted envelope
  have labelBounds := RustNfaLabelBudget.from_expr_labels width labels built
  have rowBounds (row : State) (present : row ∈ graph.states) :=
    row_lengths_fit_edge_budget graph.states row present
  obtain ⟨computed,bound⟩ := admitted_matching_cost wf resources.stateSlots wf.stateSlots word
    (edgeCount graph.states) width (edgeCount graph.states)
    (fun row present => ⟨by have h := rowBounds row present; omega,labelBounds row present⟩)
    (fun row present => by have h := rowBounds row present; omega)
  obtain ⟨answer,matched,semantics⟩ := RustNfaStep.matches_correct wf resources.stateSlots wf.stateSlots word
  refine ⟨matchesCost graph resources.stateSlots word,answer,by simp [compiledMatch,built],computed.trans matched,?_,?_⟩
  · exact semantics.trans ((interpret graph wf).accepts_iff_mathlib word).symm |>.trans (language word)
  · simpa only [matchingBudget,states,edges] using bound

end RegexRel.RustCostedCompiledMatching
