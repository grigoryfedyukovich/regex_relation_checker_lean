# RegexRel

RegexRel is a Lean 4 library for bounded regular-expression matching and language relations. It formalizes Thompson NFA, Brzozowski derivative, and Antimirov partial-derivative matching and proves that they recognize the same language. It also specifies when bounded searches decide and which witness a relation query returns.

## Model and source results

The model covers whole-string Match, Empty, Includes, Overlap, and Equivalent. The source proofs connect selected executions of the [Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker) to the Lean model under explicit assumptions. The reference proofs use the earlier compiler layout. The guarded results use certificates for the pinned Rust compiler output.

The technical report follows a character-set boundary case through the Lean proofs and explains the conditions for applying them to the pinned Rust executable. See the [public report](docs/Report.md).

## Manifesto

**An answer you rely on should be one you can check.**

When a tool says that two regular expressions are equivalent, it makes a claim about every possible input. One counterexample can refute it. A proof can establish it for all inputs.

The Rust tool and this Lean development share five commitments.

1. **Exact or undecided.** Give YES or NO only when the question is settled. If a resource limit stops the search, report UNKNOWN and the reason.
2. **Evidence with the answer.** When a relation search returns a witness, return the shortest word, breaking ties by scalar order. The empty string counts.
3. **Connect the proof to the program.** Follow the meaning of the pattern through parsing, search, and output.
4. **Write down what is assumed.** State the conditions under which the proof applies to an actual build.
5. **Challenge the checker.** Test controlled changes to the program and explain what the results establish.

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
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceRelation.Checked.Reach11
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceMatch.PublicClosure
LEAN_NUM_THREADS=1 lake build +RegexRel.SourceMatch.Trust.SequenceBlocks
lake build RegexRel
lake env lean -j1 -s65536 test/Public.lean
lake env lean -j1 -s65536 RegexRel/Audit.lean
```

The additional boundary and assumption checks use the drivers and assumption ledger from the research archive. The release audit also reads the tracked [statement-shape fixture](scripts/cases/release-shapes.tsv). Keep the drivers and fixtures matched to the checkout.

```sh
lake env lean -j1 -s65536 test/Guards.lean
lake env lean -j1 -s65536 test/Size.lean
lake env lean -j1 -s65536 scripts/PlanAssumptions.lean
lake env lean -j1 -s65536 --run scripts/Assumptions.lean
lake env lean -j1 -s65536 --run scripts/Assumptions.lean --release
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

The older `JournalMatch` and `OnlinePair` interfaces use a preflight check. The current `Match42.run` reuses its parser result. Interrupting every native allocation remains open. The native heap bound uses the specified storage contracts.

Applying the results to the pinned Rust executable still assumes correspondence for native instructions, representations, and caller states outside the proved regions. The report calls this assumption E9. See [scope and assumptions](docs/Report.md#4-scope-and-assumptions).

## Parser and character-set correspondence

Command certification and invocation record loading require the expanded semantic checks for the pinned library capture and separate checks of the syntax-help and exit decisions for the pinned CLI capture. Lean proves that both entry points refuse a failed check. See the [library checks](RegexRel/SourceMatch/Trust/SemanticAdmission12.lean) and [command refusal theorems](RegexRel/SourceRelation/Checked/Release42.lean).

In the ASCII alphabet, `[^ -~]` matches DEL (U+007F) because the excluded interval ends at tilde (U+007E). The subtraction proof checks the branch that emits the singleton endpoint. See the [subtraction proof](RegexRel/SourceMatch/Trust/CharsetSubtract12.lean).

Additional parser proofs check span operand order and relate the decoded concatenation and alternation loops, their result spans, and parser entry to the recursive model. These proofs use model services for recursive calls. See the [parser span and control-flow proofs](docs/ProofGuide.md#parser-spans-and-control-flow).

For a dot atom, the decoded character-set computation agrees with the model for the selected alphabet and newline setting. The caller proof ties those inputs and the resulting span to the dot arm of the parser. See the [dot character-set proofs](docs/ProofGuide.md#dot-character-sets).

The escape proofs cover the trailing-backslash diagnostic, literal escape values, and shorthand sets. The class proofs connect scanning to the decoded interval operations and characterize character-set construction, normalization, and membership. See the [class and escape proofs](docs/ProofGuide.md#character-classes-and-escapes).

The parser composition proof combines the decoded atom, group, and sequence paths and proves agreement with the recursive diagnostic model. The handoff proof carries the result through the existing nesting and allocation checks. See [parser composition and diagnostic handoff](docs/ProofGuide.md#parser-composition-and-diagnostic-handoff).

The report and command proofs relate decoded enum comparisons, witness rechecks, report outcomes, and exit decisions to their models. See the [proofs for witness rechecks and command exit](docs/ProofGuide.md#enum-dispatch-witness-rechecks-and-command-exit).

The command proofs use evidence from the same certificate to derive parser diagnostics, the allocation handoff, and the witness recheck decision for the worker result. See [parser and witness proofs for admitted commands](docs/ProofGuide.md#parser-and-witness-proofs-for-admitted-commands).

Five release theorems now carry the verified semantic evidence alongside their original results. An accepted invocation record carries the same evidence from its relocated library and CLI captures. See [release evidence and capture admission](docs/ProofGuide.md#release-evidence-and-capture-admission).

The typed command certificate checks selected MIR regions on the library capture used by the existing certificate. Five release wrappers carry that typed evidence under the existing hypotheses. See [typed MIR evidence in command certification](docs/ProofGuide.md#typed-mir-evidence-in-command-certification).

The parser proofs follow the cursor through class items and connect selected allocation charges to the class walk. A separate capture theorem ties the cursor, interval, and UTF-8 witness proofs to one relocated library image. See [parser and witness capture proofs](docs/ProofGuide.md#parser-and-witness-capture-proofs).

The interval-vector proofs model headers and initialized elements on a byte heap. They connect set operations to the growth rules, account for accepted allocations, and track allocation identities across address reuse. See [vector growth and allocation history](docs/ProofGuide.md#vector-growth-and-allocation-history).

The class scan proofs account for accepted vector updates and preserve the state at the first refused update. The dot growth proof runs the paid subtraction on the caller’s byte heap. See [paid class scans and dot growth](docs/ProofGuide.md#paid-class-scans-and-dot-growth).

The atom proofs derive the class and dot inputs from the parser receiver after it consumes the opening character. They follow class publication and dot dispatch to the returned result or a resource refusal. See [class publication and dot dispatch](docs/ProofGuide.md#class-publication-and-dot-dispatch).

For a pattern starting with a dot or bracketed class, the guarded entry proof follows the first atom into concatenation and accounts for the accepted charges and any resource halt. See [guarded parser entry](docs/ProofGuide.md#guarded-parser-entry-for-dot-and-class).

When the guarded parser reaches a bracketed class as its first atom and a class allocation is refused, the observer returns a certified snapshot of the live allocation registry and preserves the accepted charges, including cursor and seed setup. See [allocation state at the first class refusal](docs/ProofGuide.md#allocation-state-at-the-first-class-refusal).

The shared-heap proofs relate the parser receiver, retained character sets, and the expression vector. They account for the first plain dot append and recover the receiver position at a class refusal while preserving the captured vector reads and accepted charges. See [shared parser heap](docs/ProofGuide.md#shared-parser-heap).

The search storage proofs connect the queue, visited keys, and predecessor records to the typed search model. They initialize the store from the start closures and reconstruct a witness by reading parent links in the node table. See [search storage and witnesses](docs/ProofGuide.md#search-storage-and-witnesses).

The search expansion proofs derive representative characters from the interval labels read from live graph storage. They use the node selected for expansion to prepare the character iterator. See [graph reads and search representatives](docs/ProofGuide.md#graph-reads-and-search-representatives).

The search certificate checks the storage used at initialization and along the reached search path. When the checks succeed under the stated capacity, arithmetic, and clock conditions, the returned Boolean is true exactly when the requested relation holds. See [certified search execution](docs/ProofGuide.md#certified-search-execution).

The NFA storage proofs preserve the state vectors, start and accept states, and epsilon closures used by search. Under the compiler, representation, and certificate hypotheses, definitive answers agree with the languages of the compiled expressions. Timeouts and state limits are inconclusive. See [stored NFAs and expression languages](docs/ProofGuide.md#stored-nfas-and-expression-languages).

The allocation meter has a finite budget threshold for programs built from its request primitives. Below the threshold it identifies the first unpaid request. At and above it the accepted prefix and terminal outcome are fixed, even when placement remains unavailable. See [allocation budget thresholds](docs/ProofGuide.md#allocation-budget-thresholds).

The callback routing proofs classify calls for Match and the relation workers. They give callback-bearing wrappers their own rules and reserve the external-call path for eligible library calls. See [callback routing](docs/ProofGuide.md#callback-routing-and-traces).

The callback frame proofs give each listed first-party child a unique pinned capture. Successful selection checks the capture and typed code and starts the child at its entry instruction. See [pinned callback frames](docs/ProofGuide.md#pinned-callback-frames).

The Forward startup proof follows the captured CLI to dispatch with the checked default configuration. Given an input diagnostic returned by analysis, the runner proof follows error rendering and cleanup to the final return. See [Forward startup and diagnostics](docs/ProofGuide.md#forward-startup-and-diagnostics).

The store relocation proof transfers a checked execution to paired locations and preserves caller cells outside the mapping. The parser frame theorem applies it to the installed borrowed receiver under its child-call and library premises. See [store and parser frame relocation](docs/ProofGuide.md#store-and-parser-frame-relocation).

The parser value proofs show that encoded expressions, brace errors, and cursor results contain no store references. This supplies a premise for moving those results between parser frames. See [parser result ownership](docs/ProofGuide.md#parser-result-ownership).

The non-group atom dispatcher uses captured code for literals, dots, escapes, and bracketed classes. The class-call proof connects the checked body to the parser model. See [non-group atom calls](docs/ProofGuide.md#non-group-atom-calls).

The parser proofs transfer the captured alternation, concatenation, and repetition bodies to frames that borrow the caller’s parser state. The theorems preserve the returned value and cursor update under the stated call and frame conditions. See [recursive parser frame transfer](docs/ProofGuide.md#recursive-parser-frame-transfer).

The parser relocation proofs cover cursor reads, cursor advance, and atom execution on the borrowed frame. A separate theorem derives ranked parser budgets for both public configuration forms under the capture and input-width bounds. See [cursor and atom relocation](docs/ProofGuide.md#cursor-and-atom-relocation).

The ranked frontend composition connects parsing, state counting, and NFA construction. For inputs in the canonical scope and a capture that passes the frontend checks, the proof derives sufficient evaluator budgets and proves agreement with the frontend model. See [ranked frontend budgets](docs/ProofGuide.md#ranked-frontend-budgets).

The installed evaluator selects checked direct-call frames from the live arguments and store. The relation observer records execution details while preserving the selected code and entry point. See [installed calls and relation observations](docs/ProofGuide.md#installed-calls-and-relation-observations).

The parser evaluator proofs connect relocated cursor operations and recursive calls to the installed machine. They use the ranked schedule, checked code selection, and the stated parser service conditions. See [installed parser calls](docs/ProofGuide.md#installed-parser-calls).

The installed default Forward runner connects checked startup and dispatch to the ranked machine. Its reached call directory excludes the orientation clone bodies under the stated checks. See [installed Forward dispatch](docs/ProofGuide.md#installed-forward-dispatch).

The public-entry comparison proofs relate installed execution to the five checked command interpreters. Agreement uses the corresponding replies for direct child calls reached in the reference run. See [installed public command comparisons](docs/ProofGuide.md#installed-public-command-comparisons).

The validator proofs derive the Match recheck on canonical worker reports and the relation validator reply when the reached call has no witness. Both results use checked captures and the stated call conditions. See [checked validator replies](docs/ProofGuide.md#checked-validator-replies).

The canonical Match comparison derives the source observation and ranked call budgets from the checked interpreter. It transfers that observation to the installed Match core when the remaining reached calls agree. See [canonical Match comparison](docs/ProofGuide.md#canonical-match-comparison).

## Guard callers and forward relation call closure

The caller proofs follow braced repetition from the online atom return and identify the parsed bounds and source span passed to its guard. The analyzers compute construction time from clock readings, propagate the first error, and pass the remaining budget to the backend. The constructor checks the state count of the graph returned by the decoded builder. The command theorems carry these equalities alongside the guard evidence. See the [caller proofs](RegexRel/SourceRelation/Checked/CallerEvidence11.lean).

The relation closure proof covers the public forward relation wrappers and the canonical command-line adapter from backend selection to the common return continuation. The combined inventory for these routes and forward Match contains 255 distinct external operation signatures. Their behavior remains subject to the stated library contracts. See the [relation call closure](RegexRel/SourceRelation/Checked/Reach11.lean).

## Compiler guard correspondence

The proofs decode the compiler instructions for automaton sizing, nesting, remaining time, and repetition bounds. For all inputs to the covered blocks, the decoded operations agree with the Lean guard models. Each command theorem returns this evidence. The decoder checks the instructions independently of the pins, so regenerated pins still have to pass the semantic checks. See the [guard refinement proofs](RegexRel/SourceMatch/Trust/GuardRefinement10.lean).

## Command theorems and invocation records

The five command theorems cover `empty`, `match`, `overlap`, `includes`, and `equivalent` on the canonical forward Automata route. Relation requests use ASCII. The theorems connect the decision to measured output and accepted writes. Match also identifies the first denied allocation, its paid prefix, and the live objects at that point. See the [five command theorems](RegexRel/SourceRelation/Checked/Release42.lean).

The invocation checker recomputes the typed result and measured draft from a checked capture, argument vector, and clock readings. It then checks the write receipt, both output streams, and signed status. With independently supplied arguments, clock readings, and receipt, an accepted record is unique. See the [checker](RegexRel/SourceRelation/Checked/InvocationCheck.lean), its [soundness theorem](RegexRel/SourceRelation/Checked/InvocationSound.lean), and [record uniqueness](RegexRel/SourceRelation/Checked/InvocationIntegrity.lean).

## Peak storage

`Peak.bound` is a worst-case storage allowance calculated from input bytes, admitted automaton state counts, and the discovery cap. It bounds the modeled live charges for both relation callers. For Match, the bound covers paid allocations and the first denied request after parsing and sizing succeed. The native storage claim depends on the stated allocator, ownership, and memory contracts. See the [storage bound](RegexRel/SourceRelation/Checked/Peak.lean).

## Pinned Rust build

The proofs target a Rust RegexRel 0.1.2 debug build on x86-64 Linux, compiled with rustc 1.100.1, locked dependencies, and `panic=abort`. Changes to the executable, compiler, or build options require a new correspondence check. See the [pinned Rust source](https://github.com/grigoryfedyukovich/regex_relation_checker/commit/71350b55d632d0b783973564747c9837ac717a00).

The Rust companion adds the manifesto, verification scope, and DEL regression test. See the [Rust companion commit `8af13b9`](https://github.com/grigoryfedyukovich/regex_relation_checker/commit/8af13b95e7888603ec40d3187351b66c60319e86).

| Raw compiler output | SHA-256 |
| --- | --- |
| Library `pin.mir` | `f75285d6c465bafafc4ff85f8b11cad0281aa9047e784e2fcbf12ec0c969c0e1` |
| Command `cli.mir` | `8a85de5f1a50818927863e1098497b78e9067d2644860c991b73f6d741165e30` |
| Supplementary inlined library `inline.mir` | `31b46de2a610a60ad6717eb60930bea201856aaa15e540b7e45a6bdb6bc6aef1` |

## Command execution, output, and exit status

The command theorems connect canonical Unix invocations of Match, Empty, Overlap, Includes, and Equivalent to their typed results, measured text or JSON, exact bytes accepted on each stream, and process status. They use a certificate for the pinned compiler output and the stated command scope, memory, and clock assumptions. See the [command theorems](RegexRel/SourceRelation/Checked/Command42.lean).

The proofs cover startup errors, configuration headers, and write receipts. An answer counts as delivered only after the required writes complete. The observed status can include a CI exit or a write interruption. The storage theorem bounds the live charges in the allocation model.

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

The same cap applies separately to each automaton and to search. The research archive records the external source inputs, the 226 supplied reader entries, and the expanded checks.

At 128 nested groups the grammar can have 516 pending phase frames. The returned syntax tree has a bound of 388. Native stack and allocator behavior remain external assumptions. See the [bounds and counterexample](RegexRel/SourceMatch/NestingParser.lean).

The [guarded theorem statements](RegexRel/Fix04Release.lean) and the reference results use their respective image assumptions. Full correspondence for additional command routes remains open.

## Relation search execution

`RelationDispatch.single_worker_total` proves that the checked single-graph worker returns the source search outcome, with a journal of clock reads and drops. The theorem derives the source report under the checked image, graph, service, and resource conditions. See the [worker proof](RegexRel/OneReader/RelationDispatchSingleWorkerExact.lean).

`RelationDispatch.product_worker_total` proves the corresponding result for two-graph searches. The return-path proofs connect checked worker results to validation and report handling, with separate cases for present and absent witnesses. See the [product worker](RegexRel/OneReader/RelationDispatchProductWorkerExact.lean) and the [relation return proofs](RegexRel/OneReader/RelationDispatchFullSuffix.lean).

For canonical Forward Automata requests, `ClosedRegistry.canonical_empty` and `ClosedRegistry.canonical_binary` derive the reference public result. They prove that the installed invocation agrees when its reached child calls provide the corresponding replies. The theorems use a checked image and valid measurement records. See the [canonical relation proofs](RegexRel/OneReader/ClosedCanonicalRelation.lean).

## Default JSON output

The default Forward runner connects a checked analysis reply to modeled JSON output and the default exit policy. Given the serializer inputs, the proof records rendering clock reads and updates to the report timing fields. See the [JSON output proof](RegexRel/OneReader/ForwardCliDefaultJson.lean).

## External service contracts

The checked evaluator has an explicit contract for external library calls, allocation, and clocks. Its model specifies the returned values and store updates for covered operations. See the [external service model](RegexRel/OneReader/ReleaseTargetE3.lean).

## License

[MIT](LICENSE)
