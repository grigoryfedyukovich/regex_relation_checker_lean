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
lake build RegexRel
lake env lean -j1 -s65536 test/Public.lean
lake env lean -j1 -s65536 RegexRel/Audit.lean
```

The [API test](test/Public.lean) checks exported declarations and traverses executable definitions to catch missing calls and unintended shortcuts. It also runs standalone examples for Unicode parsing, Match and all four relations. Two further examples check the journal at a class allocation boundary and one byte below it. The [axiom audit](RegexRel/Audit.lean) rejects project axioms and checks theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`.

To replay all project modules from external imports, use Python 3.9 or later after the build. The [driver](scripts/replay.py) checks module coverage and invokes the [kernel replay](scripts/Kernel.lean). Run it separately from other memory-intensive builds.

```sh
ulimit -s 65536
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1
python3 -B scripts/replay.py
```

## Using the library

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

The allocation journal models a preflight check. Successful execution may evaluate a character class again. Single-pass interruption of every native allocation and a bound on physical peak memory remain open.

Full correspondence with the Rust implementation remains open.

## Guarded entry points for pinned Rust

The ten guarded theorems target a pinned debug build of Rust RegexRel 0.1.2 on x86-64 Linux, compiled with rustc 1.100.1 and `panic=abort`. The Rust source archive is an external input. The cap applies separately to each automaton and to search. See the [guarded theorem statements](RegexRel/Fix04Release.lean).

The reproduction materials record the source and compiler output hashes, repaired readers, remaining assumptions, and validation cases. They also explain how the decoder inventory was reconstructed from the available artifacts.

The results retain the service assumptions of the reference theorems and assume the stated depth, size, and time bounds. Explicit refusal paths and discharge of the clock and resource assumptions remain open. Memory validity and sufficient native stack space remain external obligations. See the [guard conditions](RegexRel/SourceMatch/Guarded.lean).

## License

[MIT](LICENSE)
