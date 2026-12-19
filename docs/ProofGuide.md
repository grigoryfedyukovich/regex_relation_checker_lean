# Proof guide

## Regex semantics and matching

Start with the denotation in [Core](../RegexRel/Core.lean). Character classes are interpreted by a supplied test. [Thompson matching](../RegexRel/ThompsonMatching.lean) connects an automaton to this language and proves equality with Brzozowski and Antimirov matching on every word. [Algorithm agreement](../RegexRel/AlgorithmAgreement.lean) uses these results for finite search.

Import `RegexRel` to use the public declarations.

## Parsing and compilation

[Source language](../RegexRel/RegexSourceLanguage.lean) supplies the independent meaning of patterns. [Parser completeness](../RegexRel/RustParserComplete.lean) characterizes admission and rejection. [Parsed dispatch](../RegexRel/RustParsedMatchRouteContract.lean) distinguishes worker selection from the outcome of a definitive call.

The normalization and search developments are imported by this dispatch contract. Modules with a `Rust` prefix are formal models in Lean.

## Timed NFA execution and diagnostics

The [timed loop](../RegexRel/Outer.lean) supplies the engine used by the [JSON](../RegexRel/MatchJSON.lean) and [CLI](../RegexRel/MatchCLI.lean) models. The [parser diagnostics contract](../RegexRel/ParserSites.lean) relates faults and successful parses to the modeled output. These intermediate contracts have explicit image, catalog and resource premises.

Each subject module contains the definitions and lemmas for that development. Follow the imports of the linked contract for its mathematical prerequisites.

## Reports and independent validation

[Text](../RegexRel/MatchText.lean), [byte output](../RegexRel/MatchBytes.lean) and [line structure](../RegexRel/MatchLines.lean) describe successive views of a report. The [validator](../RegexRel/MatchReport.lean) reasons about independent NFA replay. The [report contract](../RegexRel/MatchReport.lean) connects the output to the analysis, including rejection paths.

## Configuration, orientation and resource limits

[Configuration](../RegexRel/MatchConfig.lean) resolves a typed request. [Orientation](../RegexRel/MatchOrient.lean) relates the selected direction to the original subject. [Arena accounting](../RegexRel/MatchArena.lean) treats graph space as logical state and edge slots. [Clock observations](../RegexRel/MatchSource.lean) connect the timed semantics to an explicitly qualified input.

A state that occurs twice reuses its slot. A refused insertion can still cost a transition. A late poll prevents that transition entirely.

## Exact completion and agreement

[Worker completeness](../RegexRel/MatchRelG1Complete.lean) covers the NFA, Brzozowski and Antimirov workers in forward, reversed and automatic mode. [Process completeness](../RegexRel/MatchRelG2Complete.lean) carries the result into publication. [Pair agreement](../RegexRel/MatchRelG3Agreement.lean) compares definitive runs. Each run can have a different resource profile.

### Why a dead residual matters

For pattern `a` and subject `ba`, either residual worker reaches a new dead state on `b`. The [three outcomes proof](../RegexRel/MatchRelE2LiteralControls.lean) checks the following cases.

| First poll | State cap | Result | Transitions |
|---|---:|---|---:|
| Timely | 2 | NO | 1 |
| Timely | 1 | UNKNOWN because the new key cannot be stored | 1 |
| Late | 1 | UNKNOWN because the deadline expired | 0 |

The initial key occupies one slot. The second letter needs no poll in this example. Compare the [NFA first-failure cases](../RegexRel/MatchRelE1MixedControls.lean), where the worker can continue through an empty subset.

## Array implementations and captured operations

[Execution](../RegexRel/MatchRelG3Execution.lean) connects modeled parser, graph and worker calls. [Measured analysis](../RegexRel/MatchRelG3Measured.lean) carries the observations through report construction. [Array lookup](../RegexRel/MatchRelG3LookupArrays.lean) uses the same bisection operation for timed NFA matching and validation.

Some Lean files contain data derived from selected compiler operations. Proofs about these values depend on the stated decoding, call and storage contracts. The source extraction tools and native experiments belong to the separate validation archive.

## Public Match and sufficient bounds

[All typed requests](../RegexRel/MatchRelG3Endpoint.lean) covers startup and analysis outcomes. [Admitted requests](../RegexRel/MatchRelG3Admitted.lean) gives the independent `Fit` and `Member` predicates, validation bit, witness and verdict. [Publication](../RegexRel/MatchRelG3Guarantee.lean) strengthens the publication guarantee using a [duration bound](../RegexRel/MatchRelG3TimeEnvelope.lean).

For a sufficient decision rule, see `source_decides`. It assumes successful typed startup, text admission, [enough graph space](../RegexRel/MatchRelC2InputPatternSlots.lean), a state cap of at least the subject length plus one, timely observations at every subject position and representable durations. The exact rule can succeed with fewer slots and polls.

The [file service examples](../RegexRel/MatchRelG3CliFileMatrix.lean) exercise configuration precedence. The [raw NFA convenience API](../RegexRel/MatchRelG3RawApiCompletion.lean) has a separate contract. Its [zero-limit examples](../RegexRel/MatchRelG3RawApiControls.lean) explain why validated CLI assumptions matter.

## Provenance

The source snapshot is `regexrel-match-v1-m5-release-model-only.zip`, stage 2376, SHA-256 `78bf4a8e5dc9b43d058c671a4c6e06b3df75a95883656f0bbea73404e6f218ac`. The original proof distribution was checked against the archived build inventory, allowing only removal of trailing whitespace. The present distribution additionally consolidates subject modules and repairs local proof tactics as recorded in [Consolidation.md](Consolidation.md). The aggregate import file and public API checks belong to this distribution.

The reference Rust revision is [`23d3cd08`](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c). Lean can check the model without a Rust checkout.
