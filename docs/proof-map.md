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
| 6 | A quadratic estimate for Charlier expansions | `lem:chaos`, `lem:diff` | Both proved |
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
- [Cells](../PolynomialVisits/Cells.lean) and [FixedTime](../PolynomialVisits/FixedTime.lean) prove pointwise completeness for any positive product of Poisson laws. [Expansion](../PolynomialVisits/Expansion.lean) gives convergence of the series for the centered cell variable.
- [Raising](../PolynomialVisits/Raising.lean) and [FirstVariation](../PolynomialVisits/FirstVariation.lean) give the weighted difference and derivative identities, with the contribution from degree zero computed explicitly.
- [UnitDifference](../PolynomialVisits/UnitDifference.lean) splits at total degree equal to time. [Walk](../PolynomialVisits/Walk.lean) iterates this estimate on lattice paths.
- [Central](../PolynomialVisits/Central.lean) proves the estimate for arbitrary matching cells in a central band. [FirstDifferences](../PolynomialVisits/FirstDifferences.lean) specializes it to Lemma 6.2 as `PolynomialVisits.Counts.first_differences`.
- [Increments](../PolynomialVisits/Increments.lean) supplies the count laws for nested sums of independent Poisson variables. [LinearModel](../PolynomialVisits/LinearModel.lean) realizes both §6 assumptions for every window length and linear rates. This checks applicability independently of the open arithmetic coupling.
- [Divergence](../PolynomialVisits/Divergence.lean)

- [Score](../PolynomialVisits/Score.lean) and [Transport](../PolynomialVisits/Transport.lean) bound the contribution of the last step. [SecondOrder](../PolynomialVisits/SecondOrder.lean) proves (secondorder) as `PolynomialVisits.second_order` on the full integer lattice with zero extension.

Both lemmas in §6, the translated second-order estimate and the pointwise entropy inequalities in §7 are proved. The simultaneous coupling, remaining analytic estimates and limit laws are open.
