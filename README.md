# RegexRel

RegexRel is a Lean 4 library about whole-string regular expression matching and four language relations. It characterizes when a bounded search can decide, which answer it returns and which witness it selects. It also connects selected paths in the [Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c) to the mathematical model under explicit assumptions.

## Six results to start with

The compiler can run out of resources before it finishes building an automaton. What can we still prove about the work it did? The first result answers this question directly from a refused operation. The other five cover validation, parser cleanup, resource limits and command output.

| Theorem | Guarantee |
|---|---|
| [`CompilerRollback.refusal_exact`](RegexRel/SourceMatch/Trust/CompilerRollback.lean) | The first rejected operation has the reported reason. The preceding operations succeeded and left a valid partial construction. |
| [`LeafWitnessValidation.analyze_exact`](RegexRel/SourceMatch/Trust/LeafWitnessValidation.lean) | Executing the detailed validator preserves the forward analyzer's result, including its validation status. |
| [`FrameOwnership.cleanup`](RegexRel/SourceMatch/Trust/FrameOwnership.lean) | The parser produces a trace with distinct call keys and an exact release order. |
| [`FrameMatch.full_return`](RegexRel/SourceMatch/Trust/FrameMatch.lean) | The parser and forward worker together return the public Match result under the stated domain and certificate. |
| [`LiveBudget.first_stop`](RegexRel/SourceMatch/Trust/LiveBudget.lean) | A denied payload request determines the exact sequence of accepted charges, independently of what would have run next. |
| [`FrameCommand.published`](RegexRel/SourceRelation/Checked/FrameCommand.lean) | An admitted relation command with the required services and delivered write produces the specified reply, witness field, bytes and exit code. |

The first two results are independent of the literal pattern restriction. The last four cover a nonempty sequence of lowercase ASCII letters, optionally followed by the unfinished suffix `{2`. The [proof guide](docs/ProofGuide.md#compiler-refusal) gives the hypotheses and examples.

## Build and check

Use the pinned [Lean 4.37.0 toolchain](lean-toolchain) and [mathlib revision](lake-manifest.json). From the repository root, run

```sh
lake exe cache get
lake build RegexRel
lake env lean test/Public.lean
lake env lean RegexRel/Audit.lean
```

The first command retrieves prebuilt mathlib dependencies. The [API test](test/Public.lean) checks declarations through the [public import](RegexRel.lean). The [axiom audit](RegexRel/Audit.lean) rejects project axioms and checks theorem dependencies against `propext`, `Classical.choice` and `Quot.sound`. The Lean build requires no Rust checkout.

To use the library, start a Lean file with

```lean
import RegexRel

#check RegexRel.MatchRelG3Admitted.match_release_complete
#check RegexRel.RelationModel.release_complete
#check RegexRel.SourceMatch.Trust.CompilerRollback.refusal_exact
#check RegexRel.SourceMatch.Trust.LeafWitnessValidation.analyze_exact
#check RegexRel.SourceMatch.Trust.FrameOwnership.cleanup
#check RegexRel.SourceMatch.Trust.FrameMatch.full_return
#check RegexRel.SourceMatch.Trust.LiveBudget.first_stop
#check RegexRel.SourceRelation.Checked.FrameCommand.published
```

For an additional kernel replay from external imports, run `python3 -B scripts/replay.py` after the build with Python 3.9 or later and Lake on the path. The [driver](scripts/replay.py) checks the module inventory and invokes [Lean's replay routine](scripts/Kernel.lean). A full replay can require substantially more memory than elaborating individual files.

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
| Selected forward relation commands | [Checked command](RegexRel/SourceRelation/Checked/BlockCommand.lean) and [frame-based publication](RegexRel/SourceRelation/Checked/FrameCommand.lean) |

## Scope of the source proofs

For instance, `ab{2` yields an unterminated repetition at byte interval [2, 4). The proof follows the error through cleanup and shows that the worker never runs. A corresponding proof through these parser frames for arbitrary groups, alternation, character classes and successful repetition remains open.

The Rust results depend on the interpretation of compiler intermediate representation (MIR), valid memory, library and runtime services, resources and clock inputs. Publication also depends on the write result. In the original compact formatter a timing marker can overwrite part of a witness. The [proof guide](docs/ProofGuide.md) explains these limits, the guarded formatter and how to read the individual contracts. Full Rust source correspondence remains open.

## License

[MIT](LICENSE)
