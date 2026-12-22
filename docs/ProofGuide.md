# Proof guide

Use `import RegexRel` for the public library. [Public.lean](../test/Public.lean) gives the qualified names of the exported declarations. Start with the relevant result below and follow its imports to the implementation and supporting lemmas.

## Language and compilation

[Core](../RegexRel/Core.lean) defines the regex denotation, parameterized by the character-class test. [Thompson matching](../RegexRel/ThompsonMatching.lean) connects NFA execution to that denotation and proves agreement with Brzozowski and Antimirov matching on every word. [Algorithm agreement](../RegexRel/AlgorithmAgreement.lean) carries the result into finite search.

[Source language](../RegexRel/RegexSourceLanguage.lean) gives patterns their independent meaning. [Parser completeness](../RegexRel/RustParserComplete.lean) characterizes admission and rejection in the formal parser model. [Parsed dispatch](../RegexRel/RustParsedMatchRouteContract.lean) links normalization, compilation, and worker selection. The source-capture proofs below have additional premises about the interpretation of the pinned Rust implementation.

## Bounded whole-string Match

[Configuration](../RegexRel/MatchConfig.lean) resolves a typed request. [Orientation](../RegexRel/MatchOrient.lean) relates the chosen direction to the original subject. [Arena accounting](../RegexRel/MatchArena.lean) models graph space as logical slots, and [clock observations](../RegexRel/MatchSource.lean) qualify the timed execution.

| Question | Start with |
|---|---|
| What happens for every typed request, including startup and admission errors? | [`MatchRelG3Endpoint.match_release_all`](../RegexRel/MatchRelG3Endpoint.lean) |
| When is an admitted verdict definitive and correct? | [`MatchRelG3Admitted.match_release_complete`](../RegexRel/MatchRelG3Admitted.lean) |
| Do two definitive runs agree under the same pattern, subject, and policy? | [`MatchRelG3.released_definitive_pair`](../RegexRel/MatchRelG3Agreement.lean) |
| What resources suffice for a decision and publication? | [`MatchRelG3Guarantee.source_decides`](../RegexRel/MatchRelG3Guarantee.lean) |

The exact `Fit` condition counts the distinct keys of the ideal execution, including the initial key, and requires each needed clock poll to arrive strictly before the deadline. A reused key consumes no new slot. A timely transition may still be refused when there is no slot for its new key. A late poll prevents that transition. With successful startup and admission, adequate graph space, and representable timing fields, a cap of at least the subject's scalar length plus one and timely polls at all subject positions suffice. The exact condition can use fewer slots and polls.

For pattern `a` and subject `ba`, either derivative worker can stop at a dead residual on the first character. It returns NO with a timely poll and two slots. With one slot it returns UNKNOWN at insertion, and with a late first poll it returns UNKNOWN before stepping. See the [literal controls](../RegexRel/MatchRelE2LiteralControls.lean). The NFA worker may continue through an empty subset. [Report validation](../RegexRel/MatchReport.lean) checks definite claims using independent NFA replay.

## Language relations and witnesses

[The typed endpoint](../RegexRel/RelationModel/Endpoint.lean) distinguishes admission, operand-side errors, graph refusal, and timed search. [Release completeness](../RegexRel/RelationModel/Release.lean) gives YES when the requested proposition holds and the ideal search fits, NO when it fails and the search fits, and UNKNOWN when the search exceeds its state or clock limit.

| Command | Proposition | Witness when the search finds one |
|---|---|---|
| Empty | The language is empty | An accepted word, yielding NO |
| Includes | The left language is a subset of the right | A left-only word, yielding NO |
| Overlap | The languages have a common word | A common word, yielding YES |
| Equivalent | The languages are equal | A word accepted on exactly one side, yielding NO with its direction |

[Witness certificates](../RegexRel/RelationModel/Certificates.lean) characterize the decoded witness and tag. The selected word is shortest first, then lexicographically least by Unicode scalar value. An empty witness is distinct from an absent witness. [Admission and finite bounds](../RegexRel/RelationModel/Admission.lean) give sufficient resources from the original text. For graph sizes `n` and `m`, the subset key bound is 2ⁿ for a unary search and 2ⁿ × 2ᵐ for a product search. Each also needs timely polls.

## Correspondence with pinned Rust

The reference source is the [Rust revision `23d3cd08`](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c). The source layer admits selected printed MIR and gives executable interpretations of the captured operations.

| Boundary | Start with |
|---|---|
| Timed NFA and independent validation | [`timed_nfa_source_iff`](../RegexRel/SourceMatch/NfaResult.lean) and the [NFA resource profile](../RegexRel/SourceMatch/NfaProfile.lean) |
| Raw Match API and configured built-in routes | [`analyze_match_source_complete`](../RegexRel/SourceMatch/Public.lean) and [`builtin_analysis_source_complete`](../RegexRel/SourceMatch/Builtin.lean) |
| Ordinary Match CLI from configuration to publication | [`match_process_source_complete`](../RegexRel/SourceMatch/PublishTotal.lean), [`match_process_source_iff` and `match_source_decides`](../RegexRel/SourceMatch/PublishQualified.lean) |
| Canonical forward relation CLI | [Checked entry](../RegexRel/SourceRelation/Checked/CanonicalEntry.lean), [clock schedule](../RegexRel/SourceRelation/Checked/CommandSchedule.lean), and [`BlockCommand.published`](../RegexRel/SourceRelation/Checked/BlockCommand.lean) |

For the restricted parser family, [recursive frames](../RegexRel/SourceMatch/Trust/RecursiveFrames.lean) derive parser execution and exit from the original text. [Ownership](../RegexRel/SourceMatch/Trust/FrameOwnership.lean) and [history](../RegexRel/SourceMatch/Trust/FrameHistory.lean) record the ordered releases. [Live byte accounting](../RegexRel/SourceMatch/Trust/LiveBudget.lean) checks each payload request and derives the first refusal. [`FrameMatch.full_return`](../RegexRel/SourceMatch/Trust/FrameMatch.lean) connects these steps to the complete forward result under its capture certificate and resource domain. For example, `ab{2` yields an unterminated-repetition diagnostic at byte interval `[2, 4)` before graph construction. General parser coverage, including group, escape, character-class, and successful repetition paths, remains open for this frame theorem.

The interpretation assumes faithful compiler lowering, the specified library and argument-decoding contracts, valid memory and sufficient native allocation, and compatible phase clocks. Graph and payload bounds describe the modeled requests. The publication results depend on their output-service contracts. [Sink receipts](../RegexRel/SourceMatch/PublishSinks.lean) distinguish delivered bytes from short or aborting writes. [`marker_collision`](../RegexRel/SourceMatch/TextOutChecks.lean) proves that compact output can conflate distinct subjects when the pinned formatter replaces a literal timing marker. [JSON recovery](../RegexRel/SourceMatch/JsonOutBinding.lean) recovers the decision-bearing reply given the header length, backend, and orientation.

## Checking the development

Follow the [build and check commands](../README.md#build-and-check). [Audit.lean](../RegexRel/Audit.lean) checks transitive theorem dependencies against `propext`, `Classical.choice`, and `Quot.sound`. The [replay driver](../scripts/replay.py) checks that every project module is reachable from the audit and corresponds to a built object. It passes the external roots and the project order to [Kernel.lean](../scripts/Kernel.lean), which replays project declarations into the kernel from the external environment.
