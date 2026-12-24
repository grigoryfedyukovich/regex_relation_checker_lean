# RegexRel

RegexRel is a Lean 4 library for bounded regular-expression matching and language relations. It formalizes Thompson NFA, Brzozowski derivative, and Antimirov partial-derivative matching and proves that they recognize the same language. It also specifies when bounded searches decide and which witness a relation query returns.

## Model and source results

The model covers whole-string Match, Empty, Includes, Overlap, and Equivalent. The source proofs connect selected executions of the [Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker) to the Lean model under explicit assumptions. The reference proofs use the earlier compiler layout. The guarded results use certificates for the pinned Rust compiler output.

## Recursive parsing and command results

Consider the Unicode pattern `^(a|🦀){1,3}[^x]*$`. It accepts `🦀aé` and rejects `🦀ax`. To account for either result, the parser must close a group, build an alternative, apply a bounded repetition and read a negated character class. The proofs start with the pattern text and derive the recursive calls, the returned tree or diagnostic, and the order of releases.

| Entry point | What it proves |
|---|---|
| [`NestedOwnership.entry`](RegexRel/SourceMatch/Trust/NestedOwnership.lean) | A checked parser image and a byte-length bound give a receipt with the modeled parse result, distinct calls and release slots, and ordered cleanup. |
| [`NestedMatch.full_return`](RegexRel/SourceMatch/Trust/NestedMatch.lean) | Under `Public.Domain` the checked forward execution agrees with the entire public Match result. |
| [`LeafReachedParser.full_return`](RegexRel/SourceMatch/Trust/LeafReachedParser.lean) | Given an additional certificate for the inlined compiler output, the same Match result comes with evidence for the parser return sites and cleanup. |
| [`NestedAnalysis.full_return`](RegexRel/SourceRelation/Checked/NestedAnalysis.lean) | Empty, Includes, Overlap and Equivalent propagate the first operand error or return an analysis on the prepared query. |
| [`NestedPublication.full_return`](RegexRel/SourceRelation/Checked/NestedPublication.lean) | The command connects the diagnostic or ordinary reply to the modeled writes. Ordinary replies preserve the typed witness field and exit policy. |
| [`JournalMatch.outcome`](RegexRel/SourceMatch/Trust/JournalMatch.lean) | For any site limits and byte budget, an in-domain request completes with cleanup and the public result or stops at the first denied charge with the exact earlier charges. |
| [`OnlinePairAudit.right_builder_refusal`](RegexRel/SourceMatch/Trust/OnlinePairRollback.lean) | When the right compiler stops, the proof identifies its partial construction and accounts for the retained left graph and both trees during rollback. |

The [proof guide](docs/ProofGuide.md) describes the hypotheses, concrete cases and earlier results. The parser theorems cover nested inputs beyond lowercase literals. The source-level relation results cover the canonical ASCII forward Automata/Automata route.

## What a refusal means

A denied parser allocation stops the modeled operation before the worker runs. This differs from a search returning UNKNOWN after a state limit or a late poll. For example, if the right pattern needs more room than remains after the left tree is retained, [`OnlinePair.right_refusal`](RegexRel/SourceMatch/Trust/OnlinePair.lean) reports the right parse phase, the failed request and the bytes held by the left tree.

## Build and check

Use [Lean 4.37.1](lean-toolchain) and the [locked mathlib revision](lake-manifest.json). Run the following commands from a clean checkout. The Lean checks require no Rust installation.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceMatch.BuiltinPinCoverage
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceMatch.ProcessPinCoverage
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceMatch.Trust.Reach
lake build RegexRel
lake env lean -j1 -s65536 test/Public.lean
lake env lean -j1 -s65536 RegexRel/Audit.lean
```

The research archive supplies the drivers and ledgers for the additional boundary and assumption checks.

```sh
lake env lean -j1 -s65536 test/Guards.lean
lake env lean -j1 -s65536 test/Size.lean
lake env lean -j1 -s65536 scripts/PlanAssumptions.lean
lake env lean -j1 -s65536 --run scripts/Assumptions.lean
```

The [API test](test/Public.lean) checks exported declarations and traverses executable definitions to catch missing calls and unintended shortcuts. It also runs standalone examples for Unicode parsing, Match and all four relations. Two further examples check the journal at a class allocation boundary and one byte below it. The [axiom audit](RegexRel/Audit.lean) rejects project axioms and checks theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`.

To replay all project modules from external imports, use Python 3.9 or later after the build. The [driver](scripts/replay.py) checks module coverage and invokes the [kernel replay](scripts/Kernel.lean). Run it separately from other memory-intensive builds.

```sh
ulimit -s 65536
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1
python3 -B scripts/replay.py
```

## Using the library

For forward Match, start with the executable, its first-denial theorem and the combined exit theorem.

```lean
import RegexRel

open RegexRel.SourceMatch.Trust
#check Match42.certify
#check Match42.run
#check Match42.first_denial
#check Match42.inventory_exact
#check Match42.complete
```

### Earlier interfaces

The first two guarded theorems concern the specifications. The remaining eight give operation-specific guarantees and identify the public or process files they admit. The original theorem names identify the reference results.

```lean
import RegexRel

#check RegexRel.MatchRelG3Admitted.match_release_complete_fix04
#check RegexRel.RelationModel.release_complete_fix04
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry_fix04
#check RegexRel.SourceMatch.Trust.NestedMatch.full_return_fix04
#check RegexRel.SourceMatch.Trust.LeafReachedParser.full_return_fix04
#check RegexRel.SourceRelation.Checked.NestedAnalysis.full_return_fix04
#check RegexRel.SourceRelation.Checked.NestedPublication.full_return_fix04
#check RegexRel.SourceMatch.Trust.JournalMatch.outcome_fix04
#check RegexRel.SourceMatch.Trust.OnlinePair.right_refusal_fix04
#check RegexRel.SourceMatch.Trust.OnlinePairAudit.right_builder_refusal_fix04
```

## When does a search decide?

After successful preparation, `Fit` compares the ideal traversal with the available resources. The initial key counts towards capacity, and every required poll must occur strictly before the deadline. Let `P` mean membership of the original subject for Match or the requested proposition for a relation.

| Condition | Answer |
|---|---|
| `Fit` and `P` | YES |
| `Fit` and the negation of `P` | NO |
| Insufficient state capacity or a late required poll | UNKNOWN |

Syntax errors, unsupported input and construction failures are separate outcomes. For Match, a derivative worker may stop at a dead residual while an NFA worker continues. The [worked example](docs/ProofGuide.md#why-a-dead-residual-matters) shows how that affects resource use.

## Related results

The built-in analysis and publication results below use their original compiler image assumptions. The guarded theorems above specify the pinned image they require.

| Scope | Starting point |
|---|---|
| Match with Thompson, Brzozowski and Antimirov workers | [Decision rule](RegexRel/MatchRelG3Admitted.lean) and [agreement](RegexRel/MatchRelG3Agreement.lean) |
| Empty, Includes, Overlap and Equivalent | [Bounded decision](RegexRel/RelationModel/Release.lean), [finite bounds](RegexRel/RelationModel/Admission.lean) and [canonical witnesses](RegexRel/RelationModel/Certificates.lean) |
| Match analysis and publication with service assumptions | [Built-in analysis](RegexRel/SourceMatch/BuiltinQualified.lean) and [published answer](RegexRel/SourceMatch/PublishQualified.lean) |
| Selected forward relation commands | [Checked command](RegexRel/SourceRelation/Checked/BlockCommand.lean) and [nested publication](RegexRel/SourceRelation/Checked/NestedPublication.lean) |

## Scope of the source proofs

The Rust results depend on the interpretation of compiler intermediate representation (MIR), platform bounds, valid memory, library services, resources and clock inputs. Publication depends on observed writes. The original compact formatter can replace a timing marker inside a witness. The [proof guide](docs/ProofGuide.md#command-publication-and-trust) explains the consequence for recovering the witness from bytes.

The older `JournalMatch` and `OnlinePair` interfaces use a preflight check. The current `Match42.run` reuses its parser result. Interrupting every native allocation and proving a bound on physical peak memory remain open.

Full correspondence with the Rust implementation remains open.

## Command execution, output, and exit status

The command theorems connect canonical Unix invocations of Match, Empty, Overlap, Includes, and Equivalent to their typed results, measured text or JSON, exact bytes accepted on each stream, and process status. They use a certificate for the pinned compiler output and the stated command scope, memory, and clock assumptions. See the [command theorems](RegexRel/SourceRelation/Checked/Command42.lean).

The proofs cover startup errors, configuration headers, and write receipts. An answer counts as delivered only after the required writes complete. The observed status can include a CI exit or a write interruption. The storage bounds concern logical allocations, and a bound on physical peak memory remains open.

## Common results for the library and command line

`Relation42.common` proves that the library and command-line callers return the same typed result for Empty, Overlap, Includes, and Equivalent. It covers the canonical ASCII forward Automata route with a certificate for the pinned compiler output, valid builder memory, and valid clock readings. See the [common result theorem](RegexRel/SourceRelation/Checked/Relation42.lean).

The result gives either the first diagnostic or construction refusal in the checked order, or a report with measured fields. The proof identifies where search first stops and characterizes any returned witness as the least one in Unicode scalar shortlex order. The command theorems above connect this typed outcome to publication.

## Forward Match from pattern to report

Given a canonical request, a certificate for the pinned compiler output, and valid clock readings, `Match42.complete` proves that execution either stops at the first denied allocation with its paid prefix and live owners, or pays every request and returns a result. It derives `Public.Domain` when the worker runs. The journal tracks logical allocations. See the [forward Match theorem](RegexRel/SourceMatch/Trust/Match42.lean).

The same certificate covers the reachable calls in the pinned forward Match image under the stated MIR projection. The checked inventory includes 188 external operation signatures. See the [call traversal](RegexRel/SourceMatch/Trust/Reach.lean) and [operation inventory](RegexRel/SourceMatch/Trust/ReachCatalog.lean).

## Single-pass parsing and construction

`Live.run` passes the result of the executed parser into Match, and its projected journal agrees with the reference. Class opening positions strictly increase, including on early exits. `Live.prepare` records parsing, the size check, and construction in a single journal. The proof identifies the first denied request and the live owners at a refused builder write. The forward Match execution carries this journal through search, validation replay, and reporting. See [single-pass Match](RegexRel/SourceMatch/Trust/LiveForward.lean).

### Character classes and repetition

A reached character class passes directly to the repetition handler. The local proof establishes the full journal, the exact first refusal, and one terminal class event for a completed class-based repetition. The parser and builder extend this accounting to the full run. See [class-based repetition](RegexRel/SourceMatch/Trust/LiveClassRepeat.lean).

## Resource guards for parsing, construction, and search

The resource guards check nesting, state count, elapsed build time, and first refusal. The checked relation program accepts a shared compiler image. The Match and command entry points compute the guards and derive the arena layout. The worker receives the remaining deadline, and reports retain the caller's settings. See the [checked program](RegexRel/SourceMatch/Trust/GuardProgram.lean), [Match entry point](RegexRel/GuardRelease.lean), and [command entry point](RegexRel/SourceRelation/Checked/GuardRelease.lean).

The target is a Rust RegexRel 0.1.2 debug build on x86-64 Linux, compiled with rustc 1.100.1 and `panic=abort`. The same cap applies separately to each automaton and to search. The reproduction materials record the external source archive, compiler output hashes, and coverage of the 226 supplied reader entries and the expanded checks. See the [pinned Rust source](https://github.com/grigoryfedyukovich/regex_relation_checker/commit/71350b55d632d0b783973564747c9837ac717a00).

At 128 nested groups the grammar can have 516 pending phase frames. The returned syntax tree has a bound of 388. Native stack and allocator behavior remain external assumptions. See the [bounds and counterexample](RegexRel/SourceMatch/NestingParser.lean).

The [guarded theorem statements](RegexRel/Fix04Release.lean) and the reference results use their respective image assumptions. Full correspondence for additional command routes remains open.

## License

[MIT](LICENSE)
