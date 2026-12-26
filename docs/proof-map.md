# Proof map for visits

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25615310).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | The distribution as the prime cutoff varies | `th:entropy`, `th:local`, `th:visits`, `cor:one` | Open |
| 2 | A relative sieve estimate | `lem:relative` | Open |
| 3 | One coupling for all thresholds | `prop:couple` | Open |
| 4 | Short windows and moderate deviations | `th:windows`, `prop:mgf` | Open |
| 5 | Independent increments above the cutoff | `lem:poisson` | Open |
| 6 | A quadratic estimate for Charlier expansions | `lem:chaos`, `lem:diff` | 6.1 proved, 6.2 open |
| 7 | The mean correction and relative entropy | `prop:remainder`, `th:stein` | Open |
| 8 | Weighted local estimates | `prop:short` | Open |
| 9 | Returns to a prescribed level | Supporting argument | Open |
| 10 | Joint limits for moving targets in the plane | `th:curves` | Open |
| 11 | The sign carried by the small factors | `th:small` | Open |

## Verified components

- [Generating](../PolynomialVisits/Generating.lean) identifies the recurrent polynomials with the entire series in (gen).
- [TwoTimes](../PolynomialVisits/TwoTimes.lean) and [Counts](../PolynomialVisits/Counts.lean) prove (chcorr) for the actual Poisson marginals and independent increments.
- [CharlierKernel](../PolynomialVisits/CharlierKernel.lean) proves (chrow), using [Steps](../PolynomialVisits/Steps.lean).
- [Bessel](../PolynomialVisits/Bessel.lean) and [Chaos](../PolynomialVisits/Chaos.lean) give the finite and infinite Hilbert space bounds.
- [PoissonChaos](../PolynomialVisits/PoissonChaos.lean) proves Lemma 6.1 as `PolynomialVisits.Counts.chaos`. Its assumptions are the two-time laws of the process, growth of the rates and square integrability of the test variable. `Rates.of_affine` derives the growth condition for the slopes in the paper. Constructing the process from prime factors is a separate assertion in §5.
- [Divergence](../PolynomialVisits/Divergence.lean)

Lemma 6.1 and the pointwise entropy inequalities are proved. The simultaneous coupling, remaining analytic estimates and limit laws are open.
