# Local laws for large prime factors of polynomial values

[Zenodo v1](https://doi.org/10.5281/zenodo.25615310) · [Hexagon](https://hexagonmath.org/2612.07396v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/visits-sources.zip)

PDF SHA-256 · `f05af767b9200e1125afc404ea6498189a2942f48d4634b835800cebf535a565`

## Lean formalization in progress

The targets include the entropy sum, the weighted local estimates and the limiting laws for visits to moving levels.

Theorems 1.1–1.3, Corollary 1.4, Lemma 2.1, Proposition 3.1, Lemma 5.1, both lemmas in §6, Proposition 7.1 and Theorems 7.2, 10.1 and 11.1 are proved. The mixed projection, variation and Stein results apply to any fixed positive number of independent samples. This includes (weightedtv), (weightl2), (unwl2), (transfer) and (visittransfer). The estimates (localfacts), (exceptionalp), (actualmom), (actualtail), (pcmax), (pclip), (pctail), (pcllt), (rowvis) and the model Bessel estimate are proved. The simultaneous coupling, (sameshift), (dtail) and (tiltlocal) hold for arbitrary independent families, with (defect), (Eun) and (Dmoment) for each family. Equations (steinsign), (strongfreq) and (band) are also proved. Both halves of (visitmoment) are proved at every order, as are the bound for repeated times and both simplex asymptotics. All central moments converge in the model and on the arithmetic sample with any uniformly bounded perturbation of the target. The arithmetic central distribution limits in Theorem 1.3 are proved. For moving targets, the arithmetic moments of any sum of tested masses converge to the record integrals. A single moving target has the gamma limit, with all moments. Distinct leading displacements give the joint product of the gamma laws. The full Laplace formula holds for all the tested masses. The random measures converge jointly in law in the weak topology. Their tested masses converge in all joint moments, also at step functions. The groups with different leading displacements are independent in the limit, as are restrictions to disjoint time intervals. In (tiltlocal) a one-sided range suffices on the arithmetic side. Proposition 4.2 is proved, including the Gaussian bound at all levels. Theorem 4.1 is proved, including the replacement of the exact transform by its leading term. Proposition 8.1 is proved for coupled scalar paths with explicit local and exceptional-set estimates, with a smaller logarithmic factor. The application to polynomial values remains open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).
