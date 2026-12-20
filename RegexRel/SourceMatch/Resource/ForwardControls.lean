module

public import RegexRel.SourceMatch.Resource.ForwardBudget
public import RegexRel.SourceMatch.Resource.ForwardConstruction

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardControls

open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)

def config : NativeConfig := { repeatLimit := 1000, cap := 43, deadline := 1 }

def nested : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa(b{2,3}){2,4}"

def subject : String := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbb"

def synopsis (tree : Parsed) : Nat × Nat × Nat × Nat :=
  let p := planFor tree
  (p.states, p.edges, p.depth, buildCalls tree.expr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem nested_reserve :
    32 < nested.utf8ByteSize ∧
    (prepare config nested subject).toOption.map synopsis = some (108, 113, 4, 52) ∧
    workerKeys config subject = 39 := by
  cbv

theorem nested_build :
    ∃ tree graph, prepare config nested subject = .ok tree ∧
      Build.run (graphResources tree) tree = some graph ∧
      graph.states.length = 108 ∧ RustNfaArena.edgeCount graph.states = 113 := by
  have summary := nested_reserve.2.1
  cases checked : prepare config nested subject with
  | error e =>
    rw [checked] at summary
    contradiction
  | ok tree =>
    have h := prepare_ok.mp checked
    have space := graphSpace (h.2.2.1.trans (by decide))
      (graph_layout h.2.2.1 h.2.2.2.1)
    obtain ⟨g, built, _, _, _, e⟩ := from_expr_source_graph rfl h.2.1 space
    rw [checked] at summary
    change some (synopsis tree) = some (108, 113, 4, 52) at summary
    have counts := Option.some.inj summary
    exact ⟨tree, g, rfl, built,
      e.states.trans (congrArg Prod.fst counts),
      e.edges.trans (congrArg (fun x => x.2.1) counts)⟩

def aboveGraphWidth : String := "((a{1000}){1000}){1000}"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem accepted_grammar_exceeds_graph_width :
    (ParserSites.parse config.policy aboveGraphWidth).toOption.isSome = true ∧
    (match prepare config aboveGraphWidth "" with
     | .error .graphWidth => true
     | _ => false) = true := by
  cbv

set_option maxRecDepth 10000 in
theorem malformed_repetition_is_grammar_failure :
    (match prepare config "(a{3,2}){2}" "" with
     | .error (.grammar _) => true
     | _ => false) = true := by
  decide +kernel

theorem scalar_width_control :
    scalarSlots "é💡" = 2 ∧ "é💡".utf8ByteSize = 6 ∧
    workerKeys config "é💡" = 3 := by
  decide +kernel

theorem empty_input_seed : workerKeys { config with cap := 0 } "" = 1 := by
  decide +kernel

end RegexRel.SourceMatch.Resource.ForwardControls
