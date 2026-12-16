# Proof guide

## Regex semantics and matching

Start with the denotation in [Core](../RegexRel/Core.lean). Character classes are interpreted by a supplied test. [Thompson matching](../RegexRel/ThompsonMatching.lean) connects an automaton to this language and proves equality with Brzozowski and Antimirov matching on every word. [Algorithm agreement](../RegexRel/AlgorithmAgreement.lean) uses these results for finite search.

Import `RegexRel` to use the public declarations.

## Provenance

The source snapshot is `regexrel-match-v1-m5-release-model-only.zip`, stage 2376, SHA-256 `78bf4a8e5dc9b43d058c671a4c6e06b3df75a95883656f0bbea73404e6f218ac`. The proof modules were checked against the archived build inventory, allowing only removal of trailing whitespace. The aggregate import file and public API checks belong to this distribution.
