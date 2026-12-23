# RegexRel

RegexRel formalizes whole-string regular expression matching and four language relations in Lean 4. It proves when a bounded search can decide, which answer it gives and which witness it selects. The source proofs connect selected executions of the [Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker) to that model under explicit assumptions.

## Recursive parsing and command results

Consider the Unicode pattern `^(a|🦀){1,3}[^x]*$`. It accepts `🦀aé` and rejects `🦀ax`. To account for either result, the parser must close a group, build an alternative, apply a bounded repetition and read a negated character class. The proofs start with the pattern text and derive the recursive calls, the returned tree or diagnostic, and the order of releases.

| Entry point | What it proves |
|---|---|
| [`NestedOwnership.entry`](RegexRel/SourceMatch/Trust/NestedOwnership.lean) | A checked parser image and a byte-length bound give a receipt with the modeled parse result, distinct calls and release slots, and ordered cleanup. |
| [`NestedMatch.full_return`](RegexRel/SourceMatch/Trust/NestedMatch.lean) | Under `Public.Domain` the checked forward execution agrees with the entire public Match result. |
| [`LeafReachedParser.full_return`](RegexRel/SourceMatch/Trust/LeafReachedParser.lean) | Given an additional certificate for the inlined compiler output, the same Match result comes with evidence for the parser return sites and cleanup. |
| [`NestedAnalysis.full_return`](RegexRel/SourceRelation/Checked/NestedAnalysis.lean) | Empty, Includes, Overlap and Equivalent propagate the first operand error or return an analysis on the prepared query. |
| [`NestedPublication.full_return`](RegexRel/SourceRelation/Checked/NestedPublication.lean) | The command connects the diagnostic or ordinary reply to the modeled writes. Ordinary replies preserve the typed witness field and exit policy. |

The [proof guide](docs/ProofGuide.md) describes the hypotheses, concrete cases and earlier results. The parser theorems cover nested inputs beyond lowercase literals. The source-level relation results cover the canonical ASCII forward Automata/Automata route.

## Build and check

Use [Lean 4.37.1](lean-toolchain) and the [locked mathlib revision](lake-manifest.json). Run the following commands from a clean checkout. The Lean checks require no Rust installation.

```sh
lake exe cache get
lake build RegexRel
lake env lean -j1 -s65536 test/Public.lean
lake env lean -j1 -s65536 RegexRel/Audit.lean
```

The [API test](test/Public.lean) checks exported declarations and traverses executable definitions to catch missing calls and unintended shortcuts. It also runs standalone examples for Unicode parsing, Match and all four relations. The [axiom audit](RegexRel/Audit.lean) rejects project axioms and checks theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`.

To replay all project modules from external imports, use Python 3.9 or later after the build. The [driver](scripts/replay.py) checks module coverage and invokes the [kernel replay](scripts/Kernel.lean). Run it separately from other memory-intensive builds.

```sh
ulimit -s 65536
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1
python3 -B scripts/replay.py
```

## Using the library

```lean
import RegexRel

#check RegexRel.MatchRelG3Admitted.match_release_complete
#check RegexRel.RelationModel.release_complete
#check RegexRel.SourceMatch.Trust.NestedOwnership.entry
#check RegexRel.SourceMatch.Trust.NestedMatch.full_return
#check RegexRel.SourceMatch.Trust.LeafReachedParser.full_return
#check RegexRel.SourceRelation.Checked.NestedAnalysis.full_return
#check RegexRel.SourceRelation.Checked.NestedPublication.full_return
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

| Scope | Starting point |
|---|---|
| Match with Thompson, Brzozowski and Antimirov workers | [Decision rule](RegexRel/MatchRelG3Admitted.lean) and [agreement](RegexRel/MatchRelG3Agreement.lean) |
| Empty, Includes, Overlap and Equivalent | [Bounded decision](RegexRel/RelationModel/Release.lean), [finite bounds](RegexRel/RelationModel/Admission.lean) and [canonical witnesses](RegexRel/RelationModel/Certificates.lean) |
| Match analysis and publication with service assumptions | [Built-in analysis](RegexRel/SourceMatch/BuiltinQualified.lean) and [published answer](RegexRel/SourceMatch/PublishQualified.lean) |
| Selected forward relation commands | [Checked command](RegexRel/SourceRelation/Checked/BlockCommand.lean) and [nested publication](RegexRel/SourceRelation/Checked/NestedPublication.lean) |

## Scope of the source proofs

The Rust results depend on the interpretation of compiler intermediate representation (MIR), platform bounds, valid memory, library services, resources and clock inputs. Publication depends on observed writes. The original compact formatter can replace a timing marker inside a witness. The [proof guide](docs/ProofGuide.md#command-publication-and-trust) explains the consequence for recovering the witness from bytes.

Full correspondence with the Rust implementation remains open.

## License

[MIT](LICENSE)
