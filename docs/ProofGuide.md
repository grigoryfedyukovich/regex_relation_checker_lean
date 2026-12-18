# Proof guide

## Regex semantics and matching

Start with the denotation in [Core](../RegexRel/Core.lean). Character classes are interpreted by a supplied test. [Thompson matching](../RegexRel/ThompsonMatching.lean) connects an automaton to this language and proves equality with Brzozowski and Antimirov matching on every word. [Algorithm agreement](../RegexRel/AlgorithmAgreement.lean) uses these results for finite search.

Import `RegexRel` to use the public declarations.

## Parsing and compilation

[Source language](../RegexRel/RegexSourceLanguage.lean) supplies the independent meaning of patterns. [Parser completeness](../RegexRel/RustParserComplete.lean) characterizes admission and rejection. [Parsed dispatch](../RegexRel/RustParsedMatchRouteContract.lean) distinguishes worker selection from the outcome of a definitive call.

The normalization and search developments are imported by this dispatch contract. Modules with a `Rust` prefix are formal models in Lean.

## Timed NFA execution and diagnostics

The [timed loop](../RegexRel/Outer.lean) supplies the engine used by the [JSON](../RegexRel/MatchJSON.lean) and [CLI](../RegexRel/MatchCLI.lean) models. The [parser diagnostics contract](../RegexRel/ParserSites.lean) relates faults and successful parses to the modeled output. These intermediate contracts have explicit image, catalog and resource premises.

## Provenance

The source snapshot is `regexrel-match-v1-m5-release-model-only.zip`, stage 2376, SHA-256 `78bf4a8e5dc9b43d058c671a4c6e06b3df75a95883656f0bbea73404e6f218ac`. The proof modules were checked against the archived build inventory, allowing only removal of trailing whitespace. The aggregate import file and public API checks belong to this distribution.

The reference Rust revision is [`23d3cd08`](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c). Lean can check the model without a Rust checkout.
