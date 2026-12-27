# Local laws for large prime factors of polynomial values

[Zenodo v1](https://doi.org/10.5281/zenodo.25615310) · [Hexagon](https://hexagonmath.org/2612.07396v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/visits-sources.zip)

PDF SHA-256 · `f05af767b9200e1125afc404ea6498189a2942f48d4634b835800cebf535a565`

## Lean formalization

All 16 numbered results have Lean proofs, as do the opening examples and applications of §11. Corollary 1.4 and the large-divisor criterion are conditional. The required cancellation on large divisors and Chowla's conjecture remain open. The comparison package is in preparation.

Theorems 1.1–1.3 and Corollary 1.4 address entropy, local estimates and limits for visits to moving levels. The proof map identifies the arithmetic statements and the intermediate results for §§2–11. The changes document records stronger bounds, including the shorter logarithmic factor in Proposition 8.1.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).
