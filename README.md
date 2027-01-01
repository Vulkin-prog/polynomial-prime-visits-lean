# Local laws for large prime factors of polynomial values

[Zenodo v1](https://doi.org/10.5281/zenodo.25615310) · [Hexagon](https://hexagonmath.org/2612.07396v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/visits-sources.zip)

PDF SHA-256 · `f05af767b9200e1125afc404ea6498189a2942f48d4634b835800cebf535a565`

## Lean formalization

All 16 numbered results have Lean proofs, as do the opening examples and applications of §11. Corollary 1.4 and the large-divisor criterion are conditional. The required cancellation on large divisors and Chowla's conjecture remain open. The [statement map](docs/statements.md) gives direct links to 27 comparison statements and the corresponding proofs.

Theorems 1.1–1.3 and Corollary 1.4 address entropy, local estimates and limits for visits to moving levels. The proof map identifies the arithmetic statements and the intermediate results for §§2–11. The changes document records stronger bounds, including the shorter logarithmic factor in Proposition 8.1.

For the entropy and Stein bounds, a time with cutoff below $L^2$ is
admissible if each family has a positive integer $d$ with $\log d\le A$
divisible by all its common-root primes. A single factor of each such prime suffices.
At or above $L^2$ there is no carrier restriction. See the
[prime power check](scripts/PrimeCarrier.lean).

[Comparison file](VisitsChallenge.lean) · [Proofs](VisitsSolution.lean) · [Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
bash scripts/check.sh
```

The comparison file imports only Mathlib. Each of its 27 proof placeholders is a named
target of [comparator.json](comparator.json). The Solution independently defines the
objects and proves all 27 statements without importing the comparison file.
The proof library imports no arithmetic project outside Mathlib.

The local script checks the statement texts and the elaborated declarations, runs the
prime power check and two axiom audits, and traces transitive dependencies.
Four lemmas and Proposition 7.1
are checked separately from the direct comparison. The conditional implications retain
their hypotheses in both modules. Run `lake comparator` under its supported Linux
sandbox for an independent comparison of the exported proofs.

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).
