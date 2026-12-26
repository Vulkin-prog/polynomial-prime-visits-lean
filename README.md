# Local laws for large prime factors of polynomial values

[Zenodo v1](https://doi.org/10.5281/zenodo.25615310) · [Hexagon](https://hexagonmath.org/2612.07396v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/visits-sources.zip)

PDF SHA-256 · `f05af767b9200e1125afc404ea6498189a2942f48d4634b835800cebf535a565`

## Lean formalization in progress

The targets include the entropy sum, the weighted local estimates and the limiting laws for visits to moving levels.

Lemma 2.1, the estimates (localfacts), the conditioning assertions at the end of §2, (exceptionalp), (actualmom), the deviation estimate of (actualtail), both lemmas in §6 and Proposition 7.1 are proved. The simultaneous coupling, (defect), (Eun), (sameshift), (dtail), (Dmoment), Lemma 5.1 and the full weighted variation estimate (weightedtv) are proved for one sampled integer, with any number of coordinates. The four projected Poisson bounds (pcmax), (pclip), (pctail) and (pcllt), (rowvis) and the model Bessel estimate are proved for arbitrary positive dimensions. For one integer, the remaining input to Theorem 1.1 is the arithmetic maximum-atom bound. Theorem 7.2, both upper bounds in Theorem 1.2, (weightl2), (unwl2), (transfer) and (visittransfer) have explicit reductions. The tilted estimates, the arithmetic local estimates, optimality, limit laws and the assembly of independent families are still open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).
