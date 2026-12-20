# RegexRel Match 2.0 · Precompiled NFA matching

For whole-string regular expression matching, **when does a bounded checker decide?** This Lean 4 library answers that question for three algorithms, then proves the decision correct for the original input. It also specifies the output of the typed command-line model.

The [precompiled NFA result](docs/NFA.md) connects the independent validator and timed worker to the [pinned Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c) under a trusted frontend, represented storage, library and clock contracts. It builds on the [interval lookup](docs/Lookup.md). The complete pattern-to-publication result still applies to the executable Lean model. End-to-end Rust analysis remains open.

## The decision rule

A request is admitted when typed startup succeeds, the pattern is accepted under the effective policy and compilation has enough logical space. For such a request, `Fit` means the ideal run needs at most the configured number of distinct state keys, including the initial key, and every required poll occurs strictly before the deadline. The definition is independent of the worker’s answer.

| Condition | Verdict |
|---|---|
| `Fit` and the original subject belongs to the pattern language | YES |
| `Fit` and the subject does not belong | NO |
| A required state exceeds capacity or a required poll is late | UNKNOWN |

The NFA scans the whole input. A derivative worker can stop at a dead residual. [One example](docs/ProofGuide.md#why-a-dead-residual-matters) shows how a worker can decide after reading just the first letter.

The result covers the NFA, Brzozowski and Antimirov workers in forward, reversed and automatic modes. Automatic mode uses the forward direction for unary Match. Definitive answers agree across workers under the same pattern, subject and policy.

## Main theorems

For the precompiled Rust boundary, start with [timed_nfa_source_iff](RegexRel/SourceMatch/NfaResult.lean) and [matches_source_trace](RegexRel/SourceMatch/NfaMethods.lean). The [independent profile](RegexRel/SourceMatch/NfaProfile.lean) includes the raw worker’s unconditional initial insertion, including at a zero cap.

| Question | Lean declaration |
|---|---|
| What happens for every decoded request, including errors? | [`MatchRelG3Endpoint.match_release_all`](RegexRel/MatchRelG3Endpoint.lean) |
| When is an admitted answer definitive and correct? | [`MatchRelG3Admitted.match_release_complete`](RegexRel/MatchRelG3Admitted.lean) |
| Do two definitive runs agree? | [`MatchRelG3.released_definitive_pair`](RegexRel/MatchRelG3Agreement.lean) |
| Which bounds guarantee a decision and publication? | [`MatchRelG3Guarantee.source_decides`](RegexRel/MatchRelG3Guarantee.lean) |

Startup errors, unsupported patterns and insufficient compilation space have separate outcomes. A YES result identifies the original subject as its witness. Publishing the normal text or JSON report and exit status requires representable timing fields.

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

## Scope

The process accepts typed options and supplied file, decoding and diagnostic services. Clocks and phase costs are inputs. Logical capacity does not guarantee successful native allocation. The proofs leave OS argument parsing, native I/O, physical memory, compiler preservation and arbitrary third-party backends outside the claim. The release theorem concerns whole-string membership. Binary relations and shortest witnesses have separate obligations.

## License

[MIT](LICENSE)

See [consolidation](docs/Consolidation.md) for the reorganized proof modules and validation status.
