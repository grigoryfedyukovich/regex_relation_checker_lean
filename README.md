# RegexRel

This Lean 4 model follows a configured Match request through orientation, logical graph allocation and timed execution. The clock is a supplied sequence of observations. The proofs distinguish exhausted capacity from an expired deadline.

The proofs concern the executable Lean model. Full correspondence with the [Rust checker](https://github.com/grigoryfedyukovich/regex_relation_checker) remains open.

One entry point is [`RegexRel.MatchConfig.contract`](RegexRel/MatchConfig.lean).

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

## License

[MIT](LICENSE)

See [consolidation](docs/Consolidation.md) for the reorganized proof modules and validation status.
