# RegexRel

RegexRel is a Lean 4 library for bounded regular-expression matching and language relations. It formalizes Thompson NFA, Brzozowski derivative, and Antimirov partial-derivative matching and proves that they recognize the same language. It also specifies when bounded searches decide and which witness a relation query returns.

## Results

- **Match.** For an admitted pattern, the modeled checker returns YES when the subject matches and the run fits its state cap and deadline. It returns NO when the run fits and the subject does not match, and UNKNOWN when a required insertion or clock poll exceeds its limit. The completeness and agreement results cover the three workers in forward, reversed, and automatic modes. See [Match completeness](RegexRel/MatchRelG3Admitted.lean) and [agreement](RegexRel/MatchRelG3Agreement.lean).
- **Language relations.** Empty, Includes, Overlap, and Equivalent decide the corresponding propositions over the original patterns when the finite search fits. When the search finds a witness, the report gives the least one by Unicode scalar shortlex order, with the direction of a difference where applicable. See [relation completeness](RegexRel/RelationModel/Release.lean) and [witness certificates](RegexRel/RelationModel/Certificates.lean).
- **Pinned Rust correspondence.** The source models connect admitted compiler captures to worker execution, validation, and CLI publication. The [Match process theorem](RegexRel/SourceMatch/PublishQualified.lean) relates the returned verdict to the delivered reply. The [checked relation command](RegexRel/SourceRelation/Checked/BlockCommand.lean) connects admitted canonical forward commands to reports, witnesses, and output.
- **Parser frames.** The strongest [forward Match return theorem](RegexRel/SourceMatch/Trust/FrameMatch.lean) derives the parser behavior and complete modeled return for nonempty lowercase ASCII literals and the same strings ending in an unfinished `{2`. The [byte preflight](RegexRel/SourceMatch/Trust/LiveBudget.lean) derives the first modeled payload refusal on this family.

## Scope

The mathematical language results are checked in Lean. Applying the source theorems to Rust requires the stated assumptions about faithful MIR lowering and interpretation, argument and library services, memory and allocation, and clock readings. Complete CLI publication also requires delivery at the reached writes. The parser frame result has a restricted pattern family. The [proof guide](docs/ProofGuide.md) describes those boundaries and documents a compact-output collision in the pinned formatter.

## Build and check

Use Lean 4.37.0 with Lake. The [toolchain file](lean-toolchain) pins Lean and the [lockfile](lake-manifest.json) pins mathlib. From the repository root with Elan on your path, run

```sh
lake exe cache get
lake build RegexRel
lake env lean test/Public.lean
lake env lean RegexRel/Audit.lean
python3 scripts/replay.py
```

The first command obtains prebuilt mathlib dependencies. The public check exercises theorem names through `import RegexRel`. The audit checks the project's theorem dependencies against its axiom allowlist. The last command independently replays the built project declarations in dependency order, starting with only the external imports. The Lean checks require no Rust checkout.

## License

[MIT](LICENSE).
