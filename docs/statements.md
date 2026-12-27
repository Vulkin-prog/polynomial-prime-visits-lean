# Independent comparison of the statements

[Article and library map](proof-map.md) · [Proof changes](changes.md) · [Configuration](../comparator.json)

The 27 comparison statements begin with `Visits`. The library uses the prefix
`PolynomialVisits` and the same suffix. The links point to the independent statement,
its derivation in the Solution and the theorem in the proof library. The two
modules define the mathematical objects separately. Fieldwise conversion preserves
the samples, probabilities, weights, observation times and tests.

The direct comparison covers all the numbered theorems, Corollary 1.4 and
Propositions 3.1, 4.2 and 8.1. It also covers the two opening examples and
the large-divisor implications. Four elementary or topological results are
compared because they occur in the definitions. The complete proof library
includes five further numbered intermediate results. Their separate audit is
described below. One comparison package serves the whole article.

| Statement | Result | Derivation | Library |
| --- | --- | --- | --- |
| [Visits.Valuations.pi_mass](../VisitsChallenge.lean#L194) | Nonnegative product mass formula on arbitrary discrete spaces. | [proof](../VisitsSolution.lean#L193) | [CountableMass](../PolynomialVisits/CountableMass.lean#L39) |
| [Visits.Valuations.actualMean_nonneg](../VisitsChallenge.lean#L257) | The arithmetic means are nonnegative. | [proof](../VisitsSolution.lean#L257) | [EmpiricalDistribution](../PolynomialVisits/EmpiricalDistribution.lean#L58) |
| [Visits.Occupation.mass_borel](../VisitsChallenge.lean#L417) | Evaluation measurability on finite measures agrees with the Borel structure. | [proof](../VisitsSolution.lean#L418) | [MassBorel](../PolynomialVisits/MassBorel.lean#L62) |
| [Visits.Occupation.mass_countable](../VisitsChallenge.lean#L419) | The weak topology on these measures is second countable. | [proof](../VisitsSolution.lean#L421) | [MassBorel](../PolynomialVisits/MassBorel.lean#L63) |
| [Visits.Signs.opening](../VisitsChallenge.lean#L827) | Opening examples. Square-summed errors at the respective constants 1/(2√π) and 1/(2π). | [proof](../VisitsSolution.lean#L897) | [OpeningQuadratics](../PolynomialVisits/OpeningQuadratics.lean#L109) |
| [Visits.Signs.small_sign](../VisitsChallenge.lean#L831) | Theorem 11.1. Joint variation and local estimates for every bounded complex weight. | [proof](../VisitsSolution.lean#L902) | [SmallSign](../PolynomialVisits/SmallSign.lean#L91) |
| [Visits.Signs.chowla](../VisitsChallenge.lean#L834) | Corollary 1.4. The one-sided bound would imply Chowla for n²+1. | [proof](../VisitsSolution.lean#L906) | [ChowlaCriterion](../PolynomialVisits/ChowlaCriterion.lean#L78) |
| [Visits.Signs.chowla_on](../VisitsChallenge.lean#L838) | Corollary 1.4 on a subset with two divergent parity sums. | [proof](../VisitsSolution.lean#L911) | [ChowlaCriterion](../PolynomialVisits/ChowlaCriterion.lean#L73) |
| [Visits.Signs.chowla_divisors_on](../VisitsChallenge.lean#L841) | Section 11. For the signed large divisors a single divergent reciprocal sum suffices. | [proof](../VisitsSolution.lean#L915) | [DivisorTest](../PolynomialVisits/DivisorTest.lean#L102) |
| [Visits.Signs.chowla_divisors](../VisitsChallenge.lean#L844) | Section 11. Sufficient cancellation on the large divisors would imply Chowla for n²+1. | [proof](../VisitsSolution.lean#L919) | [DivisorTest](../PolynomialVisits/DivisorTest.lean#L110) |
| [Visits.Blocks.entropy](../VisitsChallenge.lean#L857) | Theorem 1.1. Bounded total entropy relative to the product with the actual means. | [proof](../VisitsSolution.lean#L933) | [BlockEntropy](../PolynomialVisits/BlockEntropy.lean#L70) |
| [Visits.Blocks.one_coupling](../VisitsChallenge.lean#L865) | Proposition 3.1. One coupling works for every time, including tilted atom bounds. | [proof](../VisitsSolution.lean#L945) | [UniformTilt](../PolynomialVisits/UniformTilt.lean#L109) |
| [Visits.Blocks.exponential_laws](../VisitsChallenge.lean#L876) | Proposition 4.2. Log transform and tilted bounds on the enlarged domain. | [proof](../VisitsSolution.lean#L964) | [LogTransform](../PolynomialVisits/LogTransform.lean#L84) |
| [Visits.Blocks.gaussian_tail](../VisitsChallenge.lean#L883) | Proposition 4.2. Uniform atom bound on the entire lattice. | [proof](../VisitsSolution.lean#L977) | [GaussianAtom](../PolynomialVisits/GaussianAtom.lean#L79) |
| [Visits.Blocks.windows](../VisitsChallenge.lean#L890) | Theorem 4.1. Uniform saddle estimates and two errors for moderate deviations. | [proof](../VisitsSolution.lean#L990) | [Windows](../PolynomialVisits/Windows.lean#L64) |
| [Visits.Blocks.stein_law](../VisitsChallenge.lean#L905) | Theorem 7.2. Projected variation and square estimates for both differences. | [proof](../VisitsSolution.lean#L1017) | [BlockEstimates](../PolynomialVisits/BlockEstimates.lean#L36) |
| [Visits.Blocks.short_windows](../VisitsChallenge.lean#L913) | Proposition 8.1. Short-window bounds with the smaller iterated logarithmic factor. | [proof](../VisitsSolution.lean#L1029) | [ShortWindows](../PolynomialVisits/ShortWindows.lean#L79) |
| [Visits.Blocks.local_laws](../VisitsChallenge.lean#L921) | Theorem 1.2. Both square bounds hold uniformly, including arbitrary tests on the full sample. | [proof](../VisitsSolution.lean#L1043) | [BlockLocal](../PolynomialVisits/BlockLocal.lean#L73) |
| [Visits.Blocks.optimality](../VisitsChallenge.lean#L926) | Theorem 1.2. Every diverging positive multiplier destroys the weighted bound in dimensions 1 and 2. | [proof](../VisitsSolution.lean#L1052) | [BlockOptimal](../PolynomialVisits/BlockOptimal.lean#L61) |
| [Visits.Blocks.line_limit](../VisitsChallenge.lean#L937) | Theorem 1.3. Folded normal limit on the line. | [proof](../VisitsSolution.lean#L1067) | [BlockLimits](../PolynomialVisits/BlockLimits.lean#L108) |
| [Visits.Blocks.plane_limit](../VisitsChallenge.lean#L942) | Theorem 1.3. Exponential limit in the plane. | [proof](../VisitsSolution.lean#L1074) | [BlockLimits](../PolynomialVisits/BlockLimits.lean#L138) |
| [Visits.Blocks.line_moments](../VisitsChallenge.lean#L947) | Theorem 1.3. All moments on the line. | [proof](../VisitsSolution.lean#L1081) | [BlockLimits](../PolynomialVisits/BlockLimits.lean#L97) |
| [Visits.Blocks.plane_moments](../VisitsChallenge.lean#L952) | Theorem 1.3. All moments in the plane. | [proof](../VisitsSolution.lean#L1088) | [BlockLimits](../PolynomialVisits/BlockLimits.lean#L124) |
| [Visits.Blocks.gamma_limit](../VisitsChallenge.lean#L960) | Theorem 1.3. Gamma limit along a displaced planar curve. | [proof](../VisitsSolution.lean#L1098) | [BlockGamma](../PolynomialVisits/BlockGamma.lean#L69) |
| [Visits.Blocks.displaced_limit](../VisitsChallenge.lean#L965) | Theorem 1.3. Distribution and all moments for a square-root displacement. | [proof](../VisitsSolution.lean#L1105) | [BlockGamma](../PolynomialVisits/BlockGamma.lean#L104) |
| [Visits.Blocks.displaced_joint](../VisitsChallenge.lean#L976) | Theorem 1.3. Distinct displacements have independent gamma limits. | [proof](../VisitsSolution.lean#L1118) | [BlockTotals](../PolynomialVisits/BlockTotals.lean#L166) |
| [Visits.Blocks.moving_visits](../VisitsChallenge.lean#L985) | Theorem 10.1. Weak convergence, Laplace formula, independence by group and all mixed moments. | [proof](../VisitsSolution.lean#L1129) | [BlockIndependence](../PolynomialVisits/BlockIndependence.lean#L73) |

## Dependency audit

On Lean 4.37.1 the traversal from the 27 targets reaches 86,024 declarations,
including 577 modules in the arithmetic and probability library. It encounters
only `propext`, `Classical.choice` and `Quot.sound`. Five of the eight declarations
in the following table occur directly or transitively in the compared proofs.
The stand-alone relative-cell and tail formulations of Lemma 2.1 and the
combined statement of Lemma 5.1 are covered by the separate audit.

## Intermediate results

These are proved in the same project. They are checked by the separate
[axiom audit](../scripts/Intermediate.lean). The dependency audit also
identifies which of these named declarations the compared proofs actually
reach. A proof can use the constituent estimates directly.

| Result | Declaration |
| --- | --- |
| Lemma 2.1, parameter range | [PolynomialVisits.Valuations.scale_eventually](../PolynomialVisits/AdmissibleSample.lean#L83) |
| Lemma 2.1, relative error | [PolynomialVisits.Valuations.Scale.relative_cell](../PolynomialVisits/PrimeLists.lean#L94) |
| Lemma 2.1, divisors | [PolynomialVisits.Valuations.Scale.divisor_cell](../PolynomialVisits/AdditionalDivisor.lean#L86) |
| Lemma 2.1, tails | [PolynomialVisits.Valuations.Scale.tails](../PolynomialVisits/RelativeTails.lean#L81) |
| Lemma 5.1 | [PolynomialVisits.Blocks.poisson_approximation](../PolynomialVisits/BlockApproximation.lean#L70) |
| Lemma 6.1 | [PolynomialVisits.Counts.chaos](../PolynomialVisits/PoissonChaos.lean#L85) |
| Lemma 6.2 | [PolynomialVisits.Counts.first_differences](../PolynomialVisits/FirstDifferences.lean#L42) |
| Proposition 7.1 | [PolynomialVisits.Counts.decomposition](../PolynomialVisits/Remainder.lean#L89) |
