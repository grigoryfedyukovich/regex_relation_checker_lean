# Proof guide

This guide follows the reference proofs by topic. For the current command theorems and the assumptions that connect them to the pinned Rust build, start with the [public report](Report.md). The compact timing-marker collision below concerns the legacy comparison model.

## Parser and character-set correspondence

The command certificate carries decoded library evidence for parser spans and control flow, character sets, escapes, enum callers, and witness and report decisions. It also carries syntax-help and exit evidence from the CLI image. Both command certification and record loading refuse failed checks. See [command certificate loading](../RegexRel/SourceRelation/Checked/CommandPin.lean) and [record refusal](../RegexRel/SourceRelation/Checked/InvocationIntegrity.lean).

## Parser spans and control flow

The [span invariant](../RegexRel/SourceMatch/Trust/ParserSpanInvariant13.lean) proves that the last child's span ends at the returned cursor in successful model sequences. The [span operand reader](../RegexRel/SourceMatch/Trust/SpanOperands13.lean) checks operand order at the pinned MIR sites.

The [sequence proofs](../RegexRel/SourceMatch/Trust/ParserSequence13.lean) and [loop proofs](../RegexRel/SourceMatch/Trust/ParserLoop13.lean) use the decoded control flow and model parser services to prove agreement for concatenation and alternation. The [entry proof](../RegexRel/SourceMatch/Trust/ParserEntry13.lean) covers propagation of alternative errors, the trailing-character check, and anchor validation at end of input.

## Dot character sets

The [dot interpreter](../RegexRel/SourceMatch/Trust/CharsetAny13.lean) proves agreement with the model on normal return. The [call bridge](../RegexRel/SourceMatch/Trust/CharsetAnyBridge13.lean) connects it to the checked alphabet, normalization, and subtraction programs and a singleton allocation receipt. The [parser caller proof](../RegexRel/SourceMatch/Trust/DotCaller13.lean) uses the scalar returned by the cursor bump, the two configuration fields, and the same span endpoints. The proofs retain assumptions about native configuration and allocation.

## Character classes and escapes

The [escape cursor](../RegexRel/SourceMatch/Trust/EscapeCursor13.lean) derives the span or trailing-backslash diagnostic after the opening backslash is consumed. The [escape value reader](../RegexRel/SourceMatch/Trust/EscapeValue13.lean) checks the returned literals and uses the admitted set operations for shorthands. A [separate reader](../RegexRel/SourceMatch/Trust/ShorthandInputs13.lean) checks the shorthand endpoints and constructor inputs.

The [class cursor proof](../RegexRel/SourceMatch/Trust/ClassCursorBridge13.lean) connects cursor and escape results to class scanning. The [class set proof](../RegexRel/SourceMatch/Trust/ClassSetBridge13.lean) connects scanning to union, intersection, and subtraction. The [character-set input reader](../RegexRel/SourceMatch/Trust/CharsetInputs13.lean) checks operands for construction, normalization, and membership. The proofs use logical sets and retain the relevant native allocation and representation assumptions.

## Parser composition and diagnostic handoff

The composition proof combines the decoded atom dispatch and group calls with the dot, class, escape, and repetition results. It proves agreement with the diagnostic parser by induction on the model's recursion budget. See [parser integration](../RegexRel/SourceMatch/Trust/ParserIntegration13.lean).

The boundary proof covers cursor initialization, default hints, and which drop branch a cleanup flag selects. The handoff proof runs the nesting scan first and preserves the outcomes of the existing allocation plan. Native allocation and cleanup still rely on the stated assumptions. See the [diagnostic boundary](../RegexRel/SourceMatch/Trust/ParserBoundary13.lean) and [parser handoff](../RegexRel/SourceMatch/Trust/ParserHandoff13.lean).

## Enum dispatch, witness rechecks, and command exit

The enum caller proof connects four decoded equality operations to their selected fields and continuations. The witness proofs connect verdict dispatch to the scheduled byte-cursor replay and its mismatch result. The report proof decodes how backend status selects a verdict, witness, or diagnostic. See [enum callers](../RegexRel/SourceMatch/Trust/EnumCallers13.lean), [witness dispatch](../RegexRel/SourceMatch/Trust/WitnessDispatch13.lean), [witness replay](../RegexRel/SourceMatch/Trust/WitnessReplay13.lean), and [report outcomes](../RegexRel/SourceMatch/Trust/ReportOutcome13.lean).

The exit proof reads the syntax-help guard and the ordinary post-write exit decision from the pinned CLI image. It uses the model contract for the failure policy. Native process exit and publication remain subject to the stated assumptions. See [command exit](../RegexRel/SourceMatch/Trust/CommandExit13.lean).

## Parser and witness proofs for admitted commands

The parser proofs use the captured parser and character-set images in the command certificate. They relate the composed parser to the public diagnostic result, sided operand reads, and the allocation handoff. See [command parser](../RegexRel/SourceRelation/Checked/CommandParser13.lean) and [command parser handoff](../RegexRel/SourceRelation/Checked/CommandParserHandoff13.lean).

The witness proof uses the byte-cursor interpreter from the same capture. The outcome proof takes the verdict and witness from the command's worker result and relates the recheck decision to the returned analysis. See [command witness replay](../RegexRel/SourceRelation/Checked/CommandWitness13.lean) and [command report outcome](../RegexRel/SourceRelation/Checked/CommandOutcome13.lean).

## Release evidence and capture admission

The five release wrappers add `Verified` to their existing results, including the Match allocation-refusal branch. It records the decoded parser, character-set, enum, report, witness, and exit facts. See [release evidence](../RegexRel/SourceRelation/Checked/ReleaseEvidence13.lean).

The capture proofs trace an accepted invocation record to the relocated library and CLI images used by its certificate. If either loader refuses its relocated image, record loading fails. The remaining native correspondence is covered by E9. See [capture admission](../RegexRel/SourceRelation/Checked/CaptureAdmission13.lean).

## Typed MIR evidence in command certification

The typed proofs connect cursor operations, scoped borrows, character-set construction and lookup, and selected enum and witness decisions to decoded MIR. The typed command checker requires the existing command certificate and the typed image for the same library capture. Its record loader reads that image from the capture admitted by the existing loader. See [typed command certification](../RegexRel/SourceRelation/Checked/TypedCommand14.lean).

The five release wrappers carry the typed evidence alongside the previous results, including allocation refusal for Match. The remaining native correspondence is still covered by E9. See [typed release theorems](../RegexRel/SourceRelation/Checked/TypedRelease14.lean).

## Parser and witness capture proofs

The typed class walk passes the updated receiver from one item to the next. The class payment proofs relate accumulation and closing-bracket publication to the existing allocation model. See the [class walk](../RegexRel/SourceMatch/Trust/MirClassWalk14.lean) and the [negated class publication proof](../RegexRel/SourceMatch/Trust/MirPaidClassNegativeAgreement14.lean).

The capture proof binds cursor operations, interval construction, and selected UTF-8 witness transfers to one relocated library image. The witness transfer uses initialized byte regions with supplied allocation metadata. See the [capture proof](../RegexRel/SourceMatch/Trust/NativeCapture14.lean) and [witness byte proofs](../RegexRel/SourceMatch/Trust/NativeWitness14.lean).

## Vector growth and allocation history

The byte-heap proofs connect the interval-vector header and payload to the pinned set operations. Growth may relocate a vector to a disjoint allocation, and the derived capacity plans use the input lengths. See [vector layout](../RegexRel/SourceMatch/Trust/VecHeader14.lean) and [set calls with growth](../RegexRel/SourceMatch/Trust/NativeGrowingCalls14.lean).

The paid push model charges the full capacity of each accepted new allocation, including spare slots. The registry history tracks retired identities when addresses are reused. The model takes allocator responses as inputs. See [paid growth](../RegexRel/SourceMatch/Trust/NativePaidGrowth14.lean) and [allocation history](../RegexRel/SourceMatch/Trust/NativeHistory14.lean).

## Paid class scans and dot growth

The class scan combines the typed cursor walk with a byte-backed accumulator. The journal relates the prefix before a refused update to execution of that prefix alone, with the same heap, registry, frame, and allocation identity count. See [class scan replay](../RegexRel/SourceMatch/Trust/NativeClassReplay14.lean) and [class journal](../RegexRel/SourceMatch/Trust/NativeClassJournal14.lean).

The dot growth proof resolves both live operands in the caller's registry and reserves output on the same heap. It checks the charges for vector growth and recovers the loan and frame information at return. See [dot growth](../RegexRel/SourceMatch/Trust/NativeDotGrowth14.lean) and [dot return](../RegexRel/SourceMatch/Trust/NativeDotReturnEntry14.lean).

## Class publication and dot dispatch

The class parser runs the member updates and both publication branches in the same caller and carries the paid journal through return. The class atom proof derives the scalar position and byte offset from the receiver used for dispatch. See [class parser](../RegexRel/SourceMatch/Trust/NativeClassParser14.lean) and [class atom](../RegexRel/SourceMatch/Trust/NativeAtomClass14.lean).

The dot atom reads the alphabet and newline flag from that receiver's configuration. The dispatch proof follows construction to the returned expression or the first unfunded growth request on the modeled heap. See [dot dispatch](../RegexRel/SourceMatch/Trust/NativeDotDispatch14.lean).

## Guarded parser entry for dot and class

The entry proof runs the nesting check before charging for cursor collection and the alternation seed. Given the required stack space, it derives the first concatenation call from that entry. See [guarded entry](../RegexRel/SourceMatch/Trust/NativeRootEntryGuard14.lean).

For a supported first dot or class, the proof follows the call into repetition and carries the resulting expression or halt and its journal back to concatenation. A delimiter, an unsupported first atom, and a resource halt have separate outcomes. The proof uses the stated stack and address bounds. See [first-atom execution](../RegexRel/SourceMatch/Trust/NativeRootRoute14.lean).

## Allocation state at the first class refusal

The observer uses the same execution and journal as the paid class parser. At the first refused member update or publication operation, the proof certifies the live allocation registry and the readable vector contents. See the [refusal observer](../RegexRel/SourceMatch/Trust/NativeClassRefusalCapture14.lean) and the [snapshot proofs](../RegexRel/SourceMatch/Trust/NativeSnapshot14.lean).

For a supported first bracketed class, the guarded entry theorem preserves the original cursor and seed charges followed by the accepted class charges. It uses the stated admission and space bounds. Cleanup after refusal remains open. See the [guarded refusal theorem](../RegexRel/SourceMatch/Trust/NativeSnapshotRoot14.lean).

## Shared parser heap

The heap model keeps the byte-backed receiver, retained character sets, and expression vector readable across disjoint writes. The guarded first plain dot proof accounts for set construction and the expression-vector append, including a refusal at either payment. See the [heap invariant](../RegexRel/SourceMatch/Trust/NativeJointHeap14.lean) and the [paid dot append](../RegexRel/SourceMatch/Trust/NativeJointPaid14.lean).

The guarded class refusal proof recovers the reached cursor from the observed scan position, including its UTF-8 offset. Restoring the receiver preserves the captured vector reads and accepted payment prefix. See the [class refusal cursor proof](../RegexRel/SourceMatch/Trust/NativeJointHalt14.lean).

## Search storage and witnesses

The queue proofs publish a successor record before enqueueing its ID and preserve the stored keys across buffer growth. The visited proof checks equality of the stored subset keys, including when their hashes collide. See [queue publication](../RegexRel/SourceMatch/Trust/NativeUseSearchEnqueue14.lean) and [visited keys](../RegexRel/SourceMatch/Trust/NativeUseSearchVisited14.lean).

The initialization proof builds the root from the start epsilon closures with no predecessor. Witness reconstruction follows the parent fields of the node table. The scan proof relates the reached physical successor attempts to the typed expansion loop under its storage and clock premises. See [search initialization](../RegexRel/SourceMatch/Trust/NativeUseSearchInit14.lean), [witness reconstruction](../RegexRel/SourceMatch/Trust/NativeUseSearchWitness14.lean), and [successor scan](../RegexRel/SourceMatch/Trust/NativeUseSearchScan14.lean).

## Graph reads and search representatives

The graph proofs track transition and label storage across updates and scoped borrows. The representative generator reads the borrowed interval slices, sorts their boundaries, and applies the pinned character predicate. See [graph storage](../RegexRel/SourceMatch/Trust/NativeJointGraphHeap14.lean) and [representative generation](../RegexRel/SourceMatch/Trust/NativeUseRepresentatives14.lean).

At a reached search expansion, the iterator preparation reads the node and its label owners from the live store. It installs an iterator over the computed characters and preserves the graph and node table for the next step. See [search alphabet](../RegexRel/SourceMatch/Trust/NativeUseSearchAlphabet14.lean) and [iterator preparation](../RegexRel/SourceMatch/Trust/NativeUseSearchPrepare14.lean).

## Certified search execution

The byte-backed driver composes node handling, representative generation, successor scans, and temporary storage cleanup. Its receipt distinguishes a witness, exhaustion, a state limit, and the two timeout sites. See the [search driver](../RegexRel/SourceMatch/Trust/NativeUseSearchDrive14.lean).

The certificate checks the initial writes and the heap layouts of the operations reached by the driver. With represented graphs and starts, an admitted execution context, and successful capacity, arithmetic, and timing checks, the theorem gives a definitive Boolean for emptiness, overlap, inclusion, or equivalence. See the [driver certificate](../RegexRel/SourceMatch/Trust/NativeUseSearchDriveCert14.lean) and [entry certificate](../RegexRel/SourceMatch/Trust/NativeUseSearchEntryCert14.lean).

## Stored NFAs and expression languages

The packing proofs store each NFA's state vector and start and accept IDs while preserving its labelled and epsilon rows. Packing a second object leaves the first graph readable. See the [NFA object](../RegexRel/SourceMatch/Trust/NativeUseSearchNfaObject14.lean) and [paired objects](../RegexRel/SourceMatch/Trust/NativeUseSearchNfaPair14.lean).

With successful compilation and the graph, start, and entry-check premises, the source theorems relate definitive answers for emptiness, overlap, inclusion, and equivalence to the expression denotations. The observation theorem handles partial resources and classifies either timeout and the state limit as inconclusive. Release-wide resource and native correspondence obligations remain open. See the [source theorems](../RegexRel/SourceMatch/Trust/NativeUseSearchSourceCert14.lean) and [search outcomes](../RegexRel/SourceMatch/Trust/NativeUseSearchObserveCert14.lean).

## Allocation budget thresholds

For a successful reference run, the accepted requests at a lower budget are the longest affordable prefix. The retry amount for the refused request is its cost minus the remaining balance. See the [prefix and retry proofs](../RegexRel/SourceMatch/Trust/NativePlacementPrefix14.lean).

The threshold theorem also covers programs with an unavailable or invalid terminal outcome. At and above the boundary the outcome and accepted request prefix are fixed, and extra funds add to the remaining balance. These statements apply to programs built from the placement meter primitives with fixed storage decisions. See the [terminal threshold proof](../RegexRel/SourceMatch/Trust/NativePlacementTerminal14.lean).

## Callback routing and traces

Use `import RegexRel.OneReader` to load the callback and trace proofs. Both entry points are built by `lake build RegexRel` and covered by the axiom audit and kernel replay.

The callback catalog defines 37 distinct wrapper rules. The interval slice-copy rule dispatches a clone callback for each element of the borrowed slice. A wrapper takes precedence over an external classification in either call census. The scope proof checks the child names requested by a dispatched wrapper. See the [callback catalog](../RegexRel/OneReader/ClosedCallbacks.lean), [routing policy](../RegexRel/OneReader/ClosedRouting.lean), and [callback scope](../RegexRel/OneReader/ClosedCallbackScope.lean).

In the plain value-memory model, a successful run corresponds to a trace when the registry satisfies the stated completeness conditions. See [trace existence](../RegexRel/OneReader/ValueTraceRealize.lean).

## Pinned callback frames

The frame selector builds child inputs for parser operations, leaf helpers, NFA operations, and report helpers. Each listed child name resolves to exactly one capture. Successful selection proves the typed capture check, the callee identity, and entry at program counter zero. The frame reserves a private allocation cell for interval constructors. See the [callback frame inventory](../RegexRel/OneReader/ClosedCallbackFrames.lean) and [frame gate](../RegexRel/OneReader/ClosedCallbackFrame.lean).

## Forward startup and diagnostics

The startup theorem follows the captured CLI to public dispatch with a live CLI packet, the default configuration, and the Forward backend. The diagnostic theorem uses the analysis service's input error and the checked diagnostic code to derive the rendered error, retirement receipts, and final return. See [default startup](../RegexRel/OneReader/ForwardCliDefaultStartup.lean) and the [diagnostic runner](../RegexRel/OneReader/ForwardCliDefaultDiagnostic.lean).

## Store and parser frame relocation

The store theorem transfers a recorded run to paired cells or fields. It requires compatible operations, code that respects the map, and corresponding answers for reached calls. It preserves the caller outside the mapped storage. See the [store transfer theorem](../RegexRel/OneReader/Relocate.lean).

The parser frame theorem applies this transfer when the reference execution works on a copied parser owner and the installed execution borrows the owner's cell. It derives the returned value and the update to the borrowed owner under the stated frame and service conditions. See the [parser frame theorem](../RegexRel/OneReader/RelocateFrame.lean).

## Parser result ownership

The proofs show that encoded expressions contain no store references. Repetition stores its child in an owned node, and concatenation and alternation store their children in owned slices. The encoded brace errors and cursor results satisfy the same property. See the [parser value proofs](../RegexRel/OneReader/RelocateSolidValue.lean).

## Non-group atom calls

The non-group atom service checks the compiler capture and dispatches literal, dot, escape, and class calls using the decoded bodies. The class proof relates the invoked body to the class model under its gate and resource premises. Recursive group calls use a separate parser service. See the [atom service](../RegexRel/OneReader/ParserAtomLeavesWorld.lean) and [class-call proof](../RegexRel/OneReader/ClassParserInvokeFinal.lean).

## Recursive parser frame transfer

The ranked parser proofs compose the captured alternation, concatenation, repetition, and atom dispatch under the stated recursion and capture conditions. See the [ranked parser composition](../RegexRel/OneReader/GroupSccNextRankCompose.lean).

The relocation theorems transfer alternation, concatenation, and repetition from a copied parser state to the installed frame with a borrowed parser and configuration. They require the stated frame room, library compatibility, and corresponding child-call replies. See the [relocated parser bodies](../RegexRel/OneReader/RelocateParser.lean).

## Cursor and atom relocation

The cursor proofs transfer peek, byte-offset calculation, and bump to the installed borrowed frame. The atom proof transfers the captured body while retaining the caller's actual configuration. See [cursor relocation](../RegexRel/OneReader/RelocateCursor.lean) and [atom relocation](../RegexRel/OneReader/RelocateAtom.lean).

The ranked parser theorem gives a sufficient call schedule for either public configuration form under the checked capture and input-size bounds. The canonical input scope supplies those bounds. See the [parser budget theorem](../RegexRel/OneReader/RelocateSccNative.lean).

## Ranked frontend budgets

The checked frontend composes parser, size, and builder runs and chooses their evaluator fuel and recursion schedules. The composition covers parser diagnostics, size refusal, and successful construction. See the [ranked frontend proof](../RegexRel/OneReader/RankedFrontend.lean).

The canonical scope supplies the input-width bounds and state-cap limit used by the arena plan. With the captured parser and builder checks, the resulting budgets suffice for agreement with the frontend model. See the [canonical scope theorem](../RegexRel/OneReader/RankedFrontendScoped.lean).

## Installed calls and relation observations

The installed machine selects direct-call frames using their pinned captures, arguments, and live store. Callback-bearing library calls use the callback programs. The relation observer records information in private slots while retaining the installed policy, selected code, and entry point. See the [installed machine](../RegexRel/OneReader/ClosedInstall.lean) and [relation observer](../RegexRel/OneReader/LiveRelationMachine.lean).

The NFA closure reader accepts a single seed in a slice packet, and the subset-step proof preserves the graph and input subset on successful return. See [closure seed decoding](../RegexRel/OneReader/NfaClosureRun.lean) and [subset-step preservation](../RegexRel/OneReader/NfaStep.lean).

## Installed parser calls

The cursor proofs follow the installed peek, offset, and bump calls. Ranked induction transfers the recursive parser calls under the checked selector and leaf-service premises. See [cursor evaluation](../RegexRel/OneReader/RelocateCursorEval.lean) and [ranked parser evaluation](../RegexRel/OneReader/RelocateRanked.lean).

The numeric selector covers the byte-offset call from a brace callback. The relocated diagnostic bodies cover the error constructors, default hint, and error join under their frame and fuel conditions. See the [numeric selector](../RegexRel/OneReader/RelocateNumericSelect.lean) and [diagnostic bodies](../RegexRel/OneReader/RelocateValueBodies.lean).

## Installed Forward dispatch

The default runner connects checked startup to the public frames selected from the live arguments. The proof relates its execution to the reference runner with the same analysis and output services. A separate theorem derives the diagnostic return once the selected analysis supplies the input error. See [runner installation](../RegexRel/OneReader/ForwardCliDefaultInstallation.lean).

The directory proof checks the pinned code of each reached analysis frame and excludes the orientation clone bodies on this Forward route. See the [checked directory](../RegexRel/OneReader/NoClonesOrdinaryRunner.lean).

## Installed public command comparisons

The comparison theorems cover Match, Empty, Overlap, Includes, and Equivalent. Given a successful reference execution and corresponding replies for its reached direct child calls, they transfer the public observation to the installed execution. See [the five comparison theorems](../RegexRel/OneReader/ClosedFive.lean) and the [observation comparison](../RegexRel/OneReader/SyncObservation.lean).

A separate control-flow proof shows that the ordinary relation bodies stay out of the wrong-query formatter after dispatch. See [ordinary relation dispatch](../RegexRel/OneReader/ClosedOrdinary.lean).

## Checked validator replies

The Match validator proof derives a consistent replay result and the checked report refresh from the canonical source-worker contract, the image checks, and the width bound. See the [Match recheck theorem](../RegexRel/OneReader/MatchValidatorLeafCanonical.lean).

The relation validator proof handles a reached call with an absent witness under the validator gate and service and fuel conditions. The remaining-call predicate excludes that handled case and retains the reply obligations for other calls. See the [no-witness reply theorem](../RegexRel/OneReader/RankValidator.lean).

## Canonical Match comparison

The checked canonical interpreter relates the Match result to the source decision, including refusal paths. It uses the image checks, canonical input scope, and measurement bounds. See the [canonical interpreter](../RegexRel/OneReader/MatchNativeStrictCanonical.lean).

The ranked comparison uses the source-derived operand budget and proves the replies for state counting, remaining budget, error-kind comparison, and analysis-error conversion. The public agreement still requires exact replies for the other reached calls. See the [ranked Match comparison](../RegexRel/OneReader/RankMatch.lean).

## Exact relation worker execution

`RelationDispatch.single_worker_from_source` starts from a successful source search run and proves that the checked worker returns the corresponding outcome and a clock and drop journal. `RelationDispatch.single_worker_total` derives the source report from search totality. The theorems require the checked image and alphabet callbacks, a well-formed graph, an admissible allocation service, a monotone clock, and the stated resource bounds. See the [single-graph worker theorems](../RegexRel/OneReader/RelationDispatchSingleWorkerExact.lean).

`RelationDispatch.product_model_total` derives the source report and its store bound for two-graph search. `RelationDispatch.product_worker_total` relates that report to the checked worker's outcome and journal under its image, graph, service, and resource hypotheses. The return-path theorems handle Empty and binary relation calls with or without a witness under the corresponding validator and report assumptions. See the [product worker theorems](../RegexRel/OneReader/RelationDispatchProductWorkerExact.lean) and [worker-to-return proofs](../RegexRel/OneReader/RelationDispatchFullSuffix.lean).

## Canonical relation comparisons

`ClosedRegistry.canonical_empty` and `ClosedRegistry.canonical_binary` derive `EmptyPublicSpec` and `BinaryPublicSpec` from the canonical input scope, checked image, and valid measurement records. Their agreement conclusions require `completeOnChildren` for the reached calls. The ranked variants `ranked_empty` and `ranked_binary` use checked validator replies and state the remaining call obligations through `LiveRelation.pending`. See the [canonical comparisons](../RegexRel/OneReader/ClosedCanonicalRelation.lean) and [ranked comparisons](../RegexRel/OneReader/RankRelation.lean).

## Default JSON output and relation diagnostics

`ForwardCli.DefaultStartup.Output.installed_report` derives the final runner state from an installed analysis reply and the serializer inputs. The state records modeled stdout, the default exit value, rendering clock reads, and timing patch receipts. `ForwardCli.DefaultStartup.Installed.diagnostic_of_first_error` connects an ordinary first-operand parse failure on Empty or a binary relation request to the diagnostic output under the checked parser and formatter conditions. See the [JSON output](../RegexRel/OneReader/ForwardCliDefaultJson.lean) and [relation diagnostic](../RegexRel/OneReader/RankCliRelation.lean) proofs.

## External service contracts

`ReleaseTarget.LibraryE3.Model` specifies external operations in the checked evaluator, including collection operations, allocation, and clocks. `Satisfies` compares a service's tags, constants, return values, and store updates with the model in checked direct-call contexts. `satisfies_model` proves that the reference model meets this contract. Callback-bearing operations remain in the installed evaluator. See the [service contracts](../RegexRel/OneReader/ReleaseTargetE3.lean).

## From pattern text to a result

Start in [`NestedMatch`](../RegexRel/SourceMatch/Trust/NestedMatch.lean). Its input is the original pattern string. The caller supplies a certificate for the checked files. The recursive computation derives the child answers, return sites and local state.

1. `parser_exact` projects the receipt to the earlier parser execution. `prepare_exact` proves the corresponding equality for preparation. Both equalities hold for arbitrary pattern strings, including parse failures.
2. [`NestedOwnership.entry`](../RegexRel/SourceMatch/Trust/NestedOwnership.lean) strengthens this to existence for `text.utf8ByteSize < 2^64`. The returned frame carries `Parse.run cfg text`. Its event log agrees with the call tree, recorded calls and release slots are distinct, and the release order consists of the nested events followed by the outer drops.
3. `NestedMatch.full_return` uses `Public.Domain` to obtain agreement with `Public.analyze` and the public result contract. The domain retains platform, parser, input, configuration, timing and graph-space assumptions. `returned_analysis` recovers the actual tree and well-formed graph behind a returned analysis.

For instance, in `é[z-a]` the initial character uses two UTF-8 bytes. The reversed range covers bytes [3, 6). The error has to survive the class return and the outer parser cleanup. In contrast, `^(a|🦀){1,3}[^x]*$` reaches the worker under the Unicode configuration with sufficient resources. The final negated class accepts `é` in `🦀aé` and rules out the last character of `🦀ax`.

### Checking the parser return sites

[`LeafReachedParser.reached`](../RegexRel/SourceMatch/Trust/LeafReachedParser.lean) takes the ordinary parser certificate, a supplementary certificate for inlined MIR and the input width bound. It produces a single receipt that accounts for the parse result, ordered cleanup, each nested return site and the outer return. For a reached error propagation block, the certificate identifies the corresponding inlined operation and shows that it preserves the error payload. It also checks the success continuations for the expected `Try` calls.

`LeafReachedParser.full_return` combines that receipt with the public Match result under `Public.Domain`. Both conclusions concern the same pattern and configuration. Establishing that the ordinary and inlined captures came from the intended Rust source and compiler remains an external check.

## From two operands to a command

[`NestedCommand.read_exact`](../RegexRel/SourceRelation/Checked/NestedCommand.lean) relates the executable reader to the earlier command semantics. [`NestedAnalysis.full_return`](../RegexRel/SourceRelation/Checked/NestedAnalysis.lean) handles Empty, Includes, Overlap and Equivalent. A failed frontend produces the same error for each caller. On successful preparation the theorem supplies a build, a search observation and a reply under its service assumptions.

For example, the shortest word in both `(a|[b-d])c*` and `d{1,3}c` is `dc`. The second expression requires at least one `d` followed by `c`, and the first allows exactly one initial `d`. The overlap answer is YES. If both operands fail to parse, the first error takes precedence.

[`NestedPublication.full_return`](../RegexRel/SourceRelation/Checked/NestedPublication.lean) assumes an admitted canonical launch, valid memory, a checked image and an in-range request. On a frontend error it uses the error timing observation to determine the diagnostic and the delivered part of the write. On success it requires construction room, a budget and compatible clock observations. It relates the ordinary reply to the process execution, typed witness and configured exit policy. The write outcome determines what the caller actually sees.

The [API test](../test/Public.lean) traverses `NestedCommand.read`. It requires the operand reader, parser, builder and search calls and excludes shortcuts through the earlier planning or process functions. This dependency test complements the equality theorems.

## The first denied request

[`JournalMatch.outcome`](../RegexRel/SourceMatch/Trust/JournalMatch.lean) quantifies over the site limits and byte budget. The certificate and `Public.Domain` suffice to derive the input width bound and one of two outcomes.

* With all charges admitted, the journal agrees with the reference list. The theorem supplies an actual receipt with cleanup and a concrete result satisfying the public Match contract.
* At refusal, the list splits into the paid prefix, the denied request and the remaining requests. Each earlier charge passes. The returned journal ends at the refusal and the later Match work does not run.

The [online parser](../RegexRel/SourceMatch/Trust/OnlineParser.lean) tracks retained storage as the cursor advances. Its [ownership proofs](../RegexRel/SourceMatch/Trust/OnlineOwnersParser.lean) describe paid and denied requests. The executable dependency checks cover the parser, the online Match call and the journaled Match call. The journaled path uses preflight and can evaluate a class again on success. A proof that the native allocator stops at every corresponding site in a single pass remains open.

### An interrupted pair

[`OnlinePair.left_first` and `right_refusal`](../RegexRel/SourceMatch/Trust/OnlinePair.lean) distinguish failure of the first parse from failure after retaining a left tree. The second parser charges the retained bytes against its room. A right-side refusal preserves the phase, the failed amount and the left tree's size.

If both parses and the left build succeed, [`OnlinePairAudit.right_builder_refusal`](../RegexRel/SourceMatch/Trust/OnlinePairRollback.lean) accounts for the right builder's local owners, the resident left graph and both trees. In a boundary test with ASCII patterns `(a|[bc]){2}` and `((d|[e-f])g){12}`, the right relocation needs 15,928 modeled bytes. One byte less refuses that attempt. Exactly that amount and one byte more give the same graphs. This value depends on the fixture and its storage policy.

## Compiler refusal

[`CompilerRollback.refusal_exact`](../RegexRel/SourceMatch/Trust/CompilerRollback.lean) starts from a single observation about the compiler of a parsed tree. For a resource policy `p`, suppose

```lean
CompilerPrefix.run tree p = .error (.refused a why)
```

The theorem identifies the state immediately before attempt `a`. The recorded operations are exactly the ones the policy admitted, in order. Each earlier attempt passed, `a` failed for reason `why`, and the automaton under construction satisfies `BuilderPrefix`. This is a statement about the partial graph. It makes no claim that the graph can already be used as a completed automaton.

The difference from [`CompilerPrefix.run_refusal`](../RegexRel/SourceMatch/Trust/CompilerPrefix.lean) is the premise about completing the unrestricted traversal. The rollback proof dispenses with it. `for_tree_tracks` follows the state through compiler calls, and `Tracks.denied` recovers the prefix at the point of failure. Even if a later operation would be invalid, it cannot change which attempt was refused first.

## Witness validation

[`LeafWitnessValidation.validate_exact`](../RegexRel/SourceMatch/Trust/LeafWitnessValidation.lean) projects the detailed execution record to the existing validator's result. `analyze_exact` lifts that equality to the forward analyzer for a supplied graph and input. It requires a [`ForwardMatch.Certificate`](../RegexRel/SourceMatch/Trust/ForwardMatch.lean) for the input files. The pattern need not belong to the literal family.

Suppose the report claims membership and the independent replay says the input fails to match, or the reverse. Given the report branch certificate, a start time and a replay result, `mismatch_retains` proves that the original report is retained with the validation error. `mismatch_residual` follows that error into the [analyzer's return path](../RegexRel/SourceMatch/Trust/LeafAnalyzeValidation.lean). These theorems describe what happens if the two answers differ. They do not assert that a correct analyzer produces such a disagreement.

## Earlier literal-frame results

The following modules live under `RegexRel.SourceMatch.Trust`. A frame records the live values at a particular call or return. A receipt records the result alongside its cleanup events.

1. [`RecursiveFrames.reached`](../RegexRel/SourceMatch/Trust/RecursiveFrames.lean) starts from nonempty lowercase ASCII text `s` or the same text with the two extra characters `{2`. The UTF-8 byte length must be below 2⁶⁴. [`FrameOwnership.cleanup`](../RegexRel/SourceMatch/Trust/FrameOwnership.lean) identifies the releases, and [`FrameHistory.events`](../RegexRel/SourceMatch/Trust/FrameHistory.lean) projects the execution to the earlier event history.
2. [`FrameMatch.full_return`](../RegexRel/SourceMatch/Trust/FrameMatch.lean) equates the execution with `Public.analyze` and proves its result contract. It requires the file certificate, this pattern family and `Public.Domain`, including bounds for slices, expression vectors, construction space and the request configuration.
3. [`LiveBudget.first_stop`](../RegexRel/SourceMatch/Trust/LiveBudget.lean) identifies the paid prefix and the first denied payload charge. [`FramePrefix.run_exact`](../RegexRel/SourceMatch/Trust/FramePrefix.lean) compares parser and compiler preflight with the earlier frontend, including the phase and retained owners.

For example, `ab{2` reaches the end while reading a repetition. The syntax error covers bytes [2, 4). Cleanup releases the live repeat base, the vector containing the earlier child, the alternative seed and the cursor, in that order. `FrameMatch.malformed` proves that this return carries the diagnostic without invoking a timed worker.

### Two operands and a limited budget

[`FramePrefix.right_stop`](../RegexRel/SourceMatch/Trust/FramePrefix.lean) distinguishes a resource refusal from a syntax error. Suppose the left literal has already been admitted. If the right parse exceeds the remaining room, the failure records the right parsing phase, denied amount and retained left tree. If both payload checks pass but the right operand ends in `{2`, `right_syntax` returns the syntax diagnostic with the same retained left tree.

[`FrameCommand.run_exact`](../RegexRel/SourceRelation/Checked/FrameCommand.lean) connects the more detailed operand parsing to the existing command semantics for the restricted inputs. The resource preflight is a separate result. This earlier route uses `JoinedCommand.plan`.

## Command publication and trust

[`BlockCommand.published`](../RegexRel/SourceRelation/Checked/BlockCommand.lean) covers admitted canonical launches for the ASCII forward Automata/Automata route. [`FrameCommand.published`](../RegexRel/SourceRelation/Checked/FrameCommand.lean) uses the restricted frame family for each operand. These results require a valid memory service, successful planning, appropriate clocks and delivery of the selected write. [`JoinedCommand.complete`](../RegexRel/SourceRelation/Checked/JoinedCommand.lean) also classifies interrupted writes.

The original compact formatter can overwrite the literal `__REGEXREL_TIMING_LINE__` inside a witness. For example, Empty on that literal has a NO answer with the literal itself as witness. Timing substitution can change the displayed word. The guarded formatter has a separate contract. Equality with the modeled output of the original formatter alone cannot guarantee recovery of the typed witness.

The source proofs refer to [Rust revision `23d3cd08`](https://github.com/grigoryfedyukovich/regex_relation_checker/tree/23d3cd08c6a346771c76a879b63e042841ee2a4c). They assume the specified connection between source and MIR, machine and library behavior, clocks and I/O. Logical payload charges do not establish physical peak memory, allocation success or native unwinding behavior. The Lean checks run independently of a native Rust build.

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

## Relations and canonical witnesses

[The relation endpoint](../RegexRel/RelationModel/Endpoint.lean) reads the original pattern or pair of patterns. The model distinguishes operand errors, construction refusal and search exhaustion. A zero cap produces a state-limit result at this boundary. The ordinary command requires positive capacity.

After successful preparation, [`release_complete`](../RegexRel/RelationModel/Release.lean) characterizes a definitive answer by the resources needed for the ideal traversal. [`certificate_iff`](../RegexRel/RelationModel/Certificates.lean) identifies the returned word and its tag. Words are ordered by length, then lexicographically by Unicode scalar value. An empty word differs from an absent witness.

| Command | YES means | If the search finds a witness |
|---|---|---|
| Empty | The language is empty | The least accepted word gives NO |
| Includes | The left language is a subset of the right | The least word in the left language alone gives NO |
| Overlap | The intersection is nonempty | The least common word gives YES |
| Equivalent | The languages are equal | The least word in the symmetric difference gives NO, with its side |

[`Admission.decide_from_text`](../RegexRel/RelationModel/Admission.lean) supplies a finite decision bound under the parsing, policy and graph assumptions. The subset-product bound can be exponential in graph size. A subject-length bound for Match would be insufficient here.

## Source snapshot

The 1,542 subject modules from `regexrel-4.1-selected-proofs.zip` (SHA-256 `ebc3b58c090bbf4c83d51e1354c7e21114a213fd426924b409697b48c28d21be`) are unchanged. The extension adds 122 modules with 604 public and 71 private explicit theorem or lemma declarations. Of 1,666 project modules, 1,665 match the archived Lean 4.37.1 replay source hashes. The one changed module is `LeafReachedParser`.

The proof sources and toolchain pins come from `RegexRel-4.1-Regenerated.tar.gz` (SHA-256 `59b25eddc9338de32a265c3ea83f1522121662a7be3b12f519ce2ce3b1ebf4e8`). The `Evidence` structure and the two theorems `reached` and `full_return` in `LeafReachedParser` come from the archive’s `recovery/recovered-c` copy. The archived Lean 4.37.1 replay predates this restoration. The [public checks](../test/Public.lean) retain the earlier checks and cover every new public theorem. Explicit declaration counts omit automatically generated lemmas. Audit and replay totals include generated entries and use different selection rules.

The native cross-check compared 1,836 parser inputs under four policies with the pinned Rust crate. The 7,344 comparisons agreed on 1,220 successful parses, 2,260 syntax errors and 3,864 unsupported inputs. These finite tests supplement the Lean proofs. The research archive and Rust toolchain are unnecessary for building the library.
