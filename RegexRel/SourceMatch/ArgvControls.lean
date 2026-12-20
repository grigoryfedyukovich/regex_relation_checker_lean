module

public import RegexRel.SourceMatch.ArgvPin
public import RegexRel.SourceMatch.ArgvSelections
public import RegexRel.SourceMatch.ConfigControls

/-! Positive and negative controls for operations before Match dispatch. -/

@[expose] public section
namespace RegexRel.SourceMatch.Argv.Controls

open Syntax (fixture recognize unsigned ci)
open MatchRelG3RawNfa.Controls (files formatter)
open MatchRelG3CliEndpoint (Input)

def absent := fixture (fun _ => false)
def present := fixture (fun _ => true)

theorem rewrite_once :
    rewrite ["r", "--draw", "dfa", "--draw=nfa"] = ["r", "draw", "dfa", "--draw=nfa"] ∧
    rewrite ["r", "--draw=", "x"] = ["r", "draw", "x"] ∧
    rewrite ["r", "--draw", "-1"] = ["r", "--draw", "-1"] ∧
    rewrite ["r", "--draw"] = ["r", "--draw"] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Clap would accept the literal subject after the separator. main rewrites
that positional value before the parser call, even in this spelling. -/
theorem draw_after_separator :
    recognize ["r", "match", "--", "x", "--draw=nfa"] =
      some ⟨{}, "x", "--draw=nfa"⟩ ∧
    rewrite ["r", "match", "--", "x", "--draw=nfa"] =
      ["r", "match", "--", "x", "draw", "nfa"] ∧
    decode absent ["r", "match", "--", "x", "--draw=nfa"] = none :=
  ⟨rfl, rfl, rfl⟩

theorem benchmark_precedence :
    observe present ["r", "match", "--", "a", "a"] = none ∧
    observe absent ["r", "match", "--", "a", "a"] = some (.matched {} "a" "a") ∧
    observe present ["r", "match", "--", "a", "match"] = some (.matched {} "a" "match") ∧
    pathToProbe ["r"] = none ∧ pathToProbe [] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem integer_bounds :
    unsigned "18446744073709551615" = some 18446744073709551615 ∧
    unsigned "18446744073709551616" = none ∧ unsigned "" = none ∧
    ci "2147483647" = some 2147483647 ∧ ci "2147483648" = none ∧ ci "2x" = none := by
  decide +kernel

theorem unsupported_spellings :
    recognize ["r", "--backend", "unknown", "match", "--", "x", "y"] = none ∧
    recognize ["r", "--backend", "hkc", "--backend", "automata", "match", "--", "x", "y"] = none ∧
    recognize ["r", "--abstraction-inner", "portfolio", "match", "--", "x", "y"] = none ∧
    recognize ["r", "match", "--", "x"] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem explicit_override :
    startup absent ["r", "--config", "explicit", "--max-states", "9", "match", "--", "a", "ba"]
      Config.Controls.selected formatter = some (.ok (Config.Controls.fixed, ByteArray.empty)) ∧
    startup absent ["r", "--config", "explicit", "match", "--", "a", "ba"]
      Config.Controls.selected formatter =
        some (.error (Config.inputFailure "max_product_states must be greater than zero")) :=
  ⟨rfl, rfl⟩

theorem rejected_before_print :
    startup absent ["r", "--max-states", "0", "--timeout-ms", "18446744073709551615",
      "--print-config", "match", "--", "x", "y"] files formatter =
        some (.error (Config.inputFailure "max_product_states must be greater than zero")) ∧
    startup absent ["r", "--timeout-ms", "18446744073709551615",
      "--print-config", "match", "--", "x", "y"] files formatter =
        some (.error MatchConfig.renderFailure) :=
  ⟨rfl, rfl⟩

theorem wrong_order :
    ¬ Syntax.Clap {absent with parseFrom := fun _ => .matched {} "y" "x"}
      ["r", "match", "--", "x", "y"] := by
  intro contract
  have bad := contract ⟨{}, "x", "y"⟩ rfl
  have diff : ("y" : String) ≠ "x" := by decide
  exact diff (Reply.matched.inj bad).2.1

theorem wrong_clap_block :
    sites PublicPin.cli16388 [(11,
      r###"_6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];"###)] =
      false := rfl

end RegexRel.SourceMatch.Argv.Controls
