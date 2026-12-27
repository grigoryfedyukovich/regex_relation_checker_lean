# What RegexRel proves

December 24, 2026 · Grigory Fedyukovich

**Abstract.** A regular expression checker can return the wrong answer even when its search algorithm is correct.
For example, dropping the last character of the ASCII alphabet during set subtraction changes the language of a negated character class.
We describe five Lean 4 theorems about a model of the Rust tool RegexRel.
They relate pattern text to membership and language relations, account for resource limits, and describe the bytes and exit status of a command.
To connect the model to one Rust build, we decode selected instructions from the compiler’s intermediate representation and prove properties of the resulting computations.
The character-set and parser refinements check the decoded computations as part of command certification and invocation replay.
Applying the theorems to the executable still requires agreement between the model and the parts of the program for which that correspondence remains unproved.

## 1. When does a proof apply to a program?

Consider a full-string match of `[^ -~]` against the single character DEL (U+007F).
In ASCII, the range from space through tilde contains codes 32 through 126.
Its complement consists of codes 0 through 31 and the singleton 127.
The answer is therefore YES.
Changing the input to tilde gives NO.

A parser can recognize the negation and the range correctly, yet pass an incomplete set to the automaton.
If subtraction discards the singleton at the upper endpoint, the automaton will reject DEL.
A proof that search decides membership in the language of that automaton would still hold.

We address two questions.
What does a completed or interrupted computation establish about the original pattern?
Which steps of the Rust computation have we shown to implement the operations in that proof?
The first question leads to a specification of five commands.
The second determines how far we can apply that specification to a particular executable.

## 2. Specification and main result

Write $L$ and $R$ for the languages of the left and right patterns under the selected alphabet and syntax policy.
Lean defines `PatternLanguage` from the grammar independently of the search procedure.
For each relation, define a target language $T$ whose words settle the question.

| Command | Target $T$ | Condition for YES on a completed search |
| --- | --- | --- |
| `empty` | $L$ | $T = ∅$ |
| `overlap` | $L ∩ R$ | $T ≠ ∅$ |
| `includes` | $L ∖ R$ | $T = ∅$ |
| `equivalent` | $(L ∖ R) ∪ (R ∖ L)$ | $T = ∅$ |

In particular, `includes` asks whether every word in the **left** language belongs to the **right** language.
For `match`, the question is whether the supplied word $w$ belongs to $L$.

**Command correctness.** The [five command theorems](../RegexRel/SourceRelation/Checked/Release42.lean) are in `RegexRel.Release42`.
Fix an accepted certificate, a canonical invocation in the scope of Section 4, and valid clock observations.
For the relations, assume the required readable, aligned builder memory.
The following claims concern the Lean execution.
Section 4 states the additional conditions for reading them as claims about Rust.

For a relation, the library and command model return the same typed outcome.
The first applicable refusal takes precedence in the order left parse, right parse, left size, right size, construction timeout.
The unary command omits the right operand.
Thus a syntax error in the right operand takes precedence over an oversized left automaton.

If execution reaches search, let $P$ denote the condition in the last column, or membership for `match`.
Let $F$ mean that the corresponding ideal computation fits the state budget and passes every required deadline check with the time left after construction.
The worker report satisfies

$$
\begin{aligned}
\mathrm{YES} &\iff F \land P,\\
\mathrm{NO} &\iff F \land \neg P,\\
\mathrm{UNKNOWN} &\iff \neg F.
\end{aligned}
$$

A search can therefore stop before deciding $P$.
The first excess state or late clock check explains the stop.
An earlier construction refusal can also yield UNKNOWN.
Invalid or unsupported syntax has its own diagnostic.

**Witnesses.** When a relation search fits, it returns a witness exactly when $T$ is nonempty.
It returns the least word by length and then by scalar order, together with its relation to the operands.
The empty word is a possible witness.
For example, `includes` on `a*` and `a+` returns NO on a completed search because the empty word belongs only to the left language.

**Memory.** For `match`, a denied allocation can precede a diagnostic or verdict.
The theorem identifies the first denied request, the paid prefix of requests and the live storage at that point.
If parsing and sizing succeed, `match_funded` excludes denial when each site has the same allowance as the total budget and that budget is at least $2^{63}$ bytes.
This sufficient bound says little about typical memory use.

**Delivery.** The command result describes the accepted bytes on each output stream and the modeled process status.
The model counts an answer as delivered only after all required writes complete.
A separate theorem, `Record.unique_inputs`, fixes the checked capture, arguments, clock readings and write receipt.
At most one parsed observation can pass under these inputs.
An independent observer must still establish which invocation actually occurred.

## 3. From pattern text to compiler instructions

The parser produces a tree whose language supplies the specification for automaton construction.
The builder produces a nondeterministic finite automaton.
Breadth-first search explores sets of reachable states, or pairs of such sets for binary relations.
Each transition consumes one scalar.
The order of exploration gives the shortest witness, and the order of scalar choices resolves ties.
The proof connects the reconstructed word to the original languages and carries the typed result through formatting and output.

The difficult step is identifying which computation the compiler implements.
Rust’s mid-level intermediate representation (MIR) describes operations and transfers of control between basic blocks.
A *pin* records the expected text of a function.
A comparison against a pin detects changes to that text.
If a developer regenerates the pins after changing Rust, the new text can match exactly even when the behavior changes.

| Connection | Evidence |
| --- | --- |
| Pattern language → Lean command model | Parser, construction, search, resource and publication theorems |
| Lean model → pinned MIR | Proofs for selected computations, with remaining correspondence assumed under E9 |
| Pinned MIR → observed execution | Compiler, machine and service contracts E1–E8 |

For the DEL example, subtraction must emit the remaining interval when its lower and upper bounds are equal.
The subtraction decoder reads the comparison operands and follows the result to the two branch destinations.
It also checks the predecessor and saturating successor operations used to advance through intervals.
The Lean proof simulates the loop over the remaining intervals and relates its output to the subtraction model.
The revised certificate rejects the tested endpoint change even when the pins are regenerated. See the [subtraction proof](../RegexRel/SourceMatch/Trust/CharsetSubtract12.lean).

The simulation represents iterators by the unconsumed suffixes of lists.
A proof about these suffixes still needs a justification that the native iterator, memory reads and calls supply the represented values.
This distinction also arises in the parser, where a branch can be correct for a given cursor even if the caller supplied the wrong cursor.
Command certification and invocation record loading require semantic evidence from the library capture and exit evidence from the CLI capture. The capture theorems trace accepted records to those relocated inputs. The five release wrappers carry the verified evidence with their existing conclusions. See [capture admission](../RegexRel/SourceRelation/Checked/CaptureAdmission13.lean) and [release evidence](../RegexRel/SourceRelation/Checked/ReleaseEvidence13.lean).

## 4. Scope and assumptions

The target is a pinned RegexRel 0.1.2 debug build on x86-64 Linux, compiled by rustc 1.100.1 with locked dependencies and `panic=abort`. The README lists the source revision and compiler output hashes. See the [build pin](../README.md#pinned-rust-build).

The Rust companion includes the DEL regression test described here. See the [Rust companion commit `8af13b9`](https://github.com/grigoryfedyukovich/regex_relation_checker/commit/8af13b95e7888603ec40d3187351b66c60319e86).
The results cover canonical forward `automata` commands.
The relations require the ASCII alphabet setting.
Match also admits Unicode.
Each input is at most 1 MiB in UTF-8.
The positive state cap is at most $2^{20}$ and the positive deadline at most $2^{32}$ milliseconds.
The cap applies separately to each automaton and to search.
Construction consumes time before the search budget is computed.
Optimized binaries, other engines, reversed search and drawing commands lie outside this scope.

Applying the Lean results to the executable requires the nine contracts below. Separately, the [axiom audit](../RegexRel/Audit.lean) checks theorem dependencies against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

| Label | Required agreement or resource |
| --- | --- |
| E1 | The pinned compiler produced the supplied MIR and the binary follows it. |
| E2 | Each interpreted instruction form has its specified meaning. |
| E3 | Library calls satisfy their contracts. The combined call inventory lists 255 external operation signatures. |
| E4 | References are aligned and readable, with allocation capacity as required by the storage bound. |
| E5 | Native frames fit the available stack at the proved depth. |
| E6 | Samples represent a monotone clock with a representable elapsed duration. |
| E7 | File operations report the actual bytes and outcomes. |
| E8 | The target has 64-bit `usize`. |
| E9 | Wherever a proof is missing, the tool’s own instructions and callers implement the corresponding Lean models on the relevant paths. |

E2 explains an individual operation, such as comparing two integers.
E9 covers remaining questions about which integers reach that operation and how the program uses its result.
It includes outstanding parser, character-set, witness, equality and caller obligations throughout the certified route.
The optional assumption audit checks the conditional result in `--release` mode. Its `--roadmap` mode reports the outstanding E9 obligation and exits with status 1. The audit uses the matching driver and assumption ledger from the research archive and the tracked [statement-shape fixture](../scripts/cases/release-shapes.tsv).

## 5. What the checks establish

Regression checks covered recompiled Rust variants and a separate set of comparison edits in the relocated MIR. The revised certificate rejected the tested program changes in those inventories after the pins were refreshed, including the variant that dropped DEL. Some compiler-generated pointer-check edits and a separate command-path edit remained admissible. An admitted edit can leave the observed result unchanged or fail when the dependent proof is rebuilt.

The earlier audit and the newer checks used different inventories. Comparisons with the unchanged executable exercise sampled inputs. The proof claims in Sections 2–4 describe the Lean model and its stated correspondence boundary. The detailed audit, comparison tables, and validation records are kept in the research archive.

## 6. Related work

Krauss and Nipkow verified a regular-expression equivalence checker in Isabelle/HOL. RegexRel uses automata and also specifies what a command reports when it encounters a limit or a malformed pattern. [Krauss and Nipkow (2012)](https://portal.fis.tum.de/en/publications/proof-pearl-regular-expression-equivalence-and-relation-algebra/)

Aeneas translates Rust into a functional representation for verification. RegexRel decodes selected computations from a fixed MIR capture. This focus on a particular compilation relates to translation validation. [Ho and Protzenko (2022)](https://arxiv.org/abs/2206.07185), [Pnueli, Siegel, and Singerman (1998)](https://dblp.org/rec/conf/tacas/PnueliSS98.html)

Sewell, Myreen, and Klein extended source-level verification of seL4 to the compiled binary. RegexRel assumes the MIR-to-binary link under E1. [Sewell, Myreen, and Klein (2013)](https://www.sel4.systems/Research/pdfs/translation-validation-verified-os-kernel.pdf)

## 7. Conclusion

The five command theorems relate answers and refusals to the original patterns under explicit resource and observation conditions.
The DEL case shows why correspondence must include the code that constructs the alphabet seen by search.
The subtraction refinement checks the endpoint decision that lost DEL.
Removing E9 requires proving that native representations, calls and returns supply the values used by such proofs throughout the command.
