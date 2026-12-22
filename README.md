# RegexRel · bounded decisions and canonical witnesses

[Checked command execution](docs/roadmap4/CheckedCommand.md) connects the original arguments and operands to parser exits, Thompson graph construction, search and CLI output. The proof covers the selected commands under explicit resource, clock, memory and write conditions. Composing all recursive parser frames and their cleanup paths remains open.

The [forward relation model](docs/relation/model.md) characterizes when Empty, Includes, Overlap and Equivalent decide. On a successful preparation, it relates the first accepting word or exhaustion to the original regular expressions and the available resources.

| Area | Proof guide |
|---|---|
| Match interpretation | [Checked MIR fragments](docs/trust/README.md) |
| Memory and time | [Built-in worker reserves](docs/resource/builtin.md) |
| Forward relations | [Search and canonical witnesses](docs/relation/witness.md) |
| Rust relation entry | [Analysis and ordinary CLI](docs/relation/command.md) |
| Prepared automata | [Unary and product loops](docs/roadmap4/Workers.md) |
| Original text | [Frontend and evidence](docs/roadmap4/Integration.md) |
| Process observations | [Clock events and output](docs/roadmap4/CommandIntegration.md) |
| Independent checking | [Evidence format and checker](docs/roadmap4/EvidenceRelease.md) |
| Guarded candidate | [Headers and live reserves](docs/roadmap4/ReserveAccounting.md) |
| Observed executions | [Witness reconstruction](docs/roadmap4/MeasuredRoutes.md) |
| Paired receipts | [Original and guarded output](docs/roadmap4/PairedReceipts.md) |
| Interrupted writes | [Headers, report prefixes and exit status](docs/roadmap4/InterruptedWrites.md) |
| Command replay | [Arguments, events and checked receipts](docs/roadmap4/CommandReplay.md) |
| Configuration files | [File snapshots and effective settings](docs/roadmap4/ConfiguredProcess.md) |
| Observed commands | [Clock bytes and device policy](docs/roadmap4/ObservedCommand.md) |
| Partial reports | [Output limits and startup failures](docs/roadmap4/StreamLimits.md) |
| Report recovery | [Reconstruction from a strict prefix](docs/roadmap4/PublicationFamily.md) |
| Paired captures | [Common file limits](docs/roadmap4/CoupledCaptures.md) |
| Independent clocks | [Decisions under different deadlines](docs/roadmap4/IndependentClocks.md) |
| Checked execution | [Parser exits, Thompson blocks and CLI output](docs/roadmap4/CheckedCommand.md) |

The relation implementation results cover the pinned forward ASCII Automata route with positive capacity and the canonical inner selection. They depend on the declared interpretation, memory, library, clock and output contracts. Full Rust verification remains open.

**Compact output warning.** A literal timing marker in a witness can change the word printed by the original Rust program. See the [reproduction](docs/roadmap4/CommandIntegration.md#reproducing-the-defect). The [guarded CLI](docs/roadmap4/GuardedRoutes.md) is a separate candidate. This repository leaves the upstream implementation unchanged.

[Build and check](#build-and-check) · [Proof sources](docs/ProofSources.md) · [Match guide](docs/ProofGuide.md) · [Relation guide](docs/Roadmap3.md) · [Implementation status](docs/Roadmap4.md)

## Match 2.0 baseline and prior results

For whole-string regular expression matching, **when does a bounded checker decide?** This Lean 4 library answers that question for three algorithms, then proves the decision correct for the original input. The [M10 process theorem](docs/Process.md) follows ordinary Match arguments through configuration, analysis, rendering, writes and exit. Under the stated frontend and service contracts it covers 84 analysis representatives and both output formats, for 252 route records and 972 selections.

The [M9 analysis theorem](docs/Builtin.md) covers the 324 typed selections across 84 analysis representatives. For an admitted pattern and a request inside the resource envelope, it derives the returned report, checks the original subject on definite answers, and proves the four verdict equivalences. The claim is conditional on the [source interpretation and service contracts](docs/Builtin.md#domain-and-trust). M10 extends that analysis with separate startup, syntax, unsupported, publication and stream-failure results.

The [M8 public analysis theorem](docs/Public.md) connects the [pinned Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c) to the original pattern language. It covers raw `analyze_match` and configured ASCII Forward Automata with the canonical Automata inner selection. The source claim depends on the specified frontend, memory, library, service and clock contracts. It builds on the [NFA worker and validator](docs/NFA.md) and [interval lookup](docs/Lookup.md).

## The decision rule

The source result requires the [machine and resource conditions](docs/Public.md#domain-and-trust) and an accepted pattern for the membership equivalences. Configured analysis first validates startup. Raw analysis accepts a supplied record and uses an effective capacity of at least one for the initial key. For such a request, `Fit` means the ideal run needs at most the configured number of distinct state keys, including the initial key, and every required poll occurs strictly before the deadline. The definition is independent of the worker’s answer.

| Condition | Verdict |
|---|---|
| `Fit` and the original subject belongs to the pattern language | YES |
| `Fit` and the subject does not belong | NO |
| A required state exceeds capacity or a required poll is late | UNKNOWN |

The NFA scans the whole input. A derivative worker can stop at a dead residual. [One example](docs/ProofGuide.md#why-a-dead-residual-matters) shows how a worker can decide after reading just the first letter.

Configured analysis covers the NFA, Brzozowski and Antimirov workers in forward, reversed and automatic modes. Automatic mode uses the forward direction for unary Match. Definitive answers agree across workers under the same pattern, subject and policy.

## Main theorems

Start with [process classification](RegexRel/SourceMatch/PublishTotal.lean), [the published answer](RegexRel/SourceMatch/PublishQualified.lean), [configured analysis](RegexRel/SourceMatch/Builtin.lean), [the joint theorem](RegexRel/SourceMatch/BuiltinQualified.lean) and [the direct library call](RegexRel/SourceMatch/Public.lean) in the `RegexRel.SourceMatch` namespace.

| Rust scope | Total classification | Accepted patterns |
|---|---|---|
| Ordinary Match CLI | `match_process_source_complete` | `match_process_source_iff` |
| Direct library | `analyze_match_source_complete` | `analyze_match_source_iff` |
| All typed built-in analysis selections | `builtin_analysis_source_complete` | `builtin_analysis_source_iff` |
| Canonical R01 analysis | `forward_automata_source_complete` | `forward_automata_source_iff` |

See the [route ledger](docs/process/routes.json), [reproduction steps](docs/process/reproduce.md) and [validation evidence](docs/process/validation.json). The [clock and budget results](RegexRel/SourceMatch/PublicBudget.lean) give a sufficient cap and prove independence from unused clock readings. Use `match_source_decides` for a sufficient bound. Pretty JSON allows recovery of the decision-bearing reply given the prefix length, backend and orientation. Compact text has a proved timing-marker collision.

For the precompiled Rust boundary, start with [timed_nfa_source_iff](RegexRel/SourceMatch/NfaResult.lean) and [matches_source_trace](RegexRel/SourceMatch/NfaMethods.lean). The [independent profile](RegexRel/SourceMatch/NfaProfile.lean) includes the raw worker’s unconditional initial insertion, including at a zero cap.

| Question about the broader model | Lean declaration |
|---|---|
| What happens for every decoded request, including errors? | [`MatchRelG3Endpoint.match_release_all`](RegexRel/MatchRelG3Endpoint.lean) |
| When is an admitted answer definitive and correct? | [`MatchRelG3Admitted.match_release_complete`](RegexRel/MatchRelG3Admitted.lean) |
| Do two definitive runs agree? | [`MatchRelG3.released_definitive_pair`](RegexRel/MatchRelG3Agreement.lean) |
| Which bounds guarantee a decision and publication? | [`MatchRelG3Guarantee.source_decides`](RegexRel/MatchRelG3Guarantee.lean) |

The model distinguishes startup errors, unsupported patterns and insufficient logical space. The Rust qualification requires adequate construction space and makes no prediction of a typed allocation error. A YES result identifies the original subject as its witness. Publishing the normal text or JSON report and exit status requires representable timing fields.

## Build and check

Use Lean 4.37.0 with Lake. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) pin the Lean and mathlib versions. From the project root with Elan on your path, run

```sh
lake exe cache get
lake build RegexRel
lake env lean test/Public.lean
lake env lean RegexRel/Audit.lean
```

The first command downloads prebuilt mathlib dependencies. [CI](.github/workflows/lean.yml) limits that download to the imported modules. The [public API test](test/Public.lean) checks that the main declarations are accessible through `import RegexRel`. The [axiom audit](RegexRel/Audit.lean) checks project theorems against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

See the [proof guide](docs/ProofGuide.md) for the individual contracts and their dependencies.

## Scope of the earlier Match result

The source result assumes faithful lowering and interpretation of the pinned MIR, external argument and library contracts, valid memory and a compatible clock supply. Full output requires delivered writes. The [trust register](docs/Process.md#domain-and-trust) explains the command boundary, buffered output, resource envelope and partial writes. Compiler correctness, later OS flushes and third-party backends remain outside scope. The earlier Match theorem concerns whole-string membership. See the [forward relation model](docs/relation/model.md) for the separate relation and witness theorems.

## License

[MIT](LICENSE)

See [consolidation](docs/Consolidation.md) for the reorganized proof modules and validation status.
