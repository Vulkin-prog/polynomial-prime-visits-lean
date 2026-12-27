# Proof map for visits

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25615310).
All sixteen numbered results have Lean proofs. The unnumbered applications are listed below. The large-divisor cancellation in §11 remains open.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | The distribution as the prime cutoff varies | `th:entropy`, `th:local`, `th:visits`, `cor:one` | Theorems 1.1–1.3 and Corollary 1.4 proved |
| 2 | A relative sieve estimate | `lem:relative` | Proved |
| 3 | One coupling for all thresholds | `prop:couple` | Proved for arbitrary independent families, with a one-sided extension |
| 4 | Short windows and moderate deviations | `th:windows`, `prop:mgf` | Theorem 4.1 and Proposition 4.2 proved |
| 5 | Independent increments above the cutoff | `lem:poisson` | Proved for all independent blocks |
| 6 | A quadratic estimate for Charlier expansions | `lem:chaos`, `lem:diff` | Both proved |
| 7 | The mean correction and relative entropy | `prop:remainder`, `th:stein` | Both proved, including the estimates for mixed projections |
| 8 | Weighted local estimates | `prop:short` | Proved with a smaller logarithmic factor |
| 9 | Returns to a prescribed level | Supporting argument | Both moment bounds, central moment limits on both spaces and arithmetic sharpness proved |
| 10 | Joint limits for moving targets in the plane | `th:curves` | Theorem 10.1 proved, including independence and joint moments |
| 11 | The sign carried by the small factors | `th:small` | Theorem 11.1 proved. Applications and conditional reductions proved |

The [comparison map](statements.md) identifies the 27 targets and the five intermediate results checked separately.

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
- [Increments](../PolynomialVisits/Increments.lean) supplies the count laws for nested sums of independent Poisson variables. [LinearModel](../PolynomialVisits/LinearModel.lean) realizes both §6 assumptions for every window length and linear rates. The arithmetic version uses the coupling of Proposition 3.1.
- [Divergence](../PolynomialVisits/Divergence.lean)

- [Score](../PolynomialVisits/Score.lean) and [Transport](../PolynomialVisits/Transport.lean) bound the contribution of the last step. [SecondOrder](../PolynomialVisits/SecondOrder.lean) proves (secondorder) as `PolynomialVisits.second_order` on the full integer lattice with zero extension.

- [SignedLaw](../PolynomialVisits/SignedLaw.lean) treats complex weights and total variation. [ShiftCell](../PolynomialVisits/ShiftCell.lean), [ShiftBound](../PolynomialVisits/ShiftBound.lean), [Minkowski](../PolynomialVisits/Minkowski.lean) and [ShiftSum](../PolynomialVisits/ShiftSum.lean) construct the central part and sum its weighted squared norm.
- [EuclideanShift](../PolynomialVisits/EuclideanShift.lean) converts (shiftlaw) to the moment in [ShiftMoment](../PolynomialVisits/ShiftMoment.lean). [ShiftTails](../PolynomialVisits/ShiftTails.lean), [ShiftPartition](../PolynomialVisits/ShiftPartition.lean) and [Shell](../PolynomialVisits/Shell.lean) handle the complementary variation. [PoissonExponential](../PolynomialVisits/PoissonExponential.lean) proves the exponential tail bound from the Poisson marginals.
- [Remainder](../PolynomialVisits/Remainder.lean), `Counts.decomposition`, proves both bounds in Proposition 7.1 for any common test of modulus at most one. The input is a coupling satisfying the stated mismatch, rate and shift bounds. The arithmetic construction is given in the coupling and transfer sections below.

- [GridMean](../PolynomialVisits/GridMean.lean) and [PoissonLinear](../PolynomialVisits/PoissonLinear.lean) give the moment formulas. [PoissonQuadratic](../PolynomialVisits/PoissonQuadratic.lean) proves (exactchisq). [PoissonReverse](../PolynomialVisits/PoissonReverse.lean) gives the second exact identity with the corrected denominator.
- [PoissonComparison](../PolynomialVisits/PoissonComparison.lean), [CountLattice](../PolynomialVisits/CountLattice.lean) and [TransferredCost](../PolynomialVisits/TransferredCost.lean) pass from the integer lattice to the corrected law on the nonnegative lattice.
- [Entropy](../PolynomialVisits/Entropy.lean) bounds total variation. [PoissonProjection](../PolynomialVisits/PoissonProjection.lean) proves (projectionkl) and the minimum property. [EntropySplit](../PolynomialVisits/EntropySplit.lean), [ShiftEntropy](../PolynomialVisits/ShiftEntropy.lean) and [CoupledEntropy](../PolynomialVisits/CoupledEntropy.lean) deduce a finite sum estimate from (logtail).
- [LogCell](../PolynomialVisits/LogCell.lean), [LogDensity](../PolynomialVisits/LogDensity.lean) and [Fourth](../PolynomialVisits/Fourth.lean) prove (logtail) from the moment and atom estimates. [LargeTimes](../PolynomialVisits/LargeTimes.lean) also treats bounded times.
- [EntropyTheorem](../PolynomialVisits/EntropyTheorem.lean), `Counts.entropy_theorem`, proves the three conclusions of Theorem 1.1 for any process with the stated probabilistic inputs. The later arithmetic estimates supply the fourth moment, maximum atom, mean approximation and common coupling for the prime counts.

- [FiberLaw](../PolynomialVisits/FiberLaw.lean) and [ProjectedCost](../PolynomialVisits/ProjectedCost.lean) give the projection inequality for an arbitrary map. [ProjectLaw](../PolynomialVisits/ProjectLaw.lean) and [Peak](../PolynomialVisits/Peak.lean) compute the projected weighted laws and their atom bounds. [WeightedProjection](../PolynomialVisits/WeightedProjection.lean), `Joint.weighted_projection`, gives (weightl2) under the inputs of Proposition 7.1 and the two maximum-atom bounds.

- [SteinCell](../PolynomialVisits/SteinCell.lean) and [SteinEnergy](../PolynomialVisits/SteinEnergy.lean) give the discrete summation by parts inequality. [TangentLattice](../PolynomialVisits/TangentLattice.lean), [DeltaCorrection](../PolynomialVisits/DeltaCorrection.lean), [MeanTransfer](../PolynomialVisits/MeanTransfer.lean) and [Fluctuation](../PolynomialVisits/Fluctuation.lean) change the comparison law. [DeviationEnergy](../PolynomialVisits/DeviationEnergy.lean), [Annulus](../PolynomialVisits/Annulus.lean) and [SteinBudget](../PolynomialVisits/SteinBudget.lean) sum the central difference bounds.
- [FourthPoisson](../PolynomialVisits/FourthPoisson.lean) gives the Poisson fourth moment. [CostInequalities](../PolynomialVisits/CostInequalities.lean), [Envelope](../PolynomialVisits/Envelope.lean), [Multipliers](../PolynomialVisits/Multipliers.lean), [CentralDifference](../PolynomialVisits/CentralDifference.lean) and [OuterDifference](../PolynomialVisits/OuterDifference.lean) handle both tails with fourth moments. [CentralTransfer](../PolynomialVisits/CentralTransfer.lean), [DifferenceTransfer](../PolynomialVisits/DifferenceTransfer.lean) and [SteinTheorem](../PolynomialVisits/SteinTheorem.lean) combine these inequalities. [StartStein](../PolynomialVisits/StartStein.lean) and [SteinAll](../PolynomialVisits/SteinAll.lean) include the initial indices. The declaration `stein_all` states the probability reduction of both estimates with scale $(\sqrt j)^d$.

## Projections and §8

- [ScalarMass](../PolynomialVisits/ScalarMass.lean), [ShiftMajorant](../PolynomialVisits/ShiftMajorant.lean), [LiftLattice](../PolynomialVisits/LiftLattice.lean), [PackedFibers](../PolynomialVisits/PackedFibers.lean) prove the uniform fiber bound by disjoint translates.
- [TiltedFibers](../PolynomialVisits/TiltedFibers.lean), [TiltGradient](../PolynomialVisits/TiltGradient.lean), [ProjectedGradient](../PolynomialVisits/ProjectedGradient.lean), [ProjectionCoordinates](../PolynomialVisits/ProjectionCoordinates.lean), [ProjectedUniform](../PolynomialVisits/ProjectedUniform.lean), [PoissonBounds](../PolynomialVisits/PoissonBounds.lean) give `poisson_bounds` for every fixed surjective additive map of free lattices. The input is a vector of nonnegative parameters within a bounded distance of a positive linear profile.
- [KLProjected](../PolynomialVisits/KLProjected.lean), [Unweighted](../PolynomialVisits/Unweighted.lean) prove `projected_kl` and `PoissonBounds.unweighted` under the mean, entropy and atom estimates.
- [LocalError](../PolynomialVisits/LocalError.lean), [LevelTransfer](../PolynomialVisits/LevelTransfer.lean), [VisitDuality](../PolynomialVisits/VisitDuality.lean), [VisitTransfer](../PolynomialVisits/VisitTransfer.lean) give `Joint.transfer` and `Joint.visit_transfer`. Here the suprema are expressed by uniformity over all deterministic choices, one per time.

- [LatticeVariation](../PolynomialVisits/LatticeVariation.lean), [ModelVariation](../PolynomialVisits/ModelVariation.lean), [MeanVariation](../PolynomialVisits/MeanVariation.lean) prove `Counts.weighted_tv` and quantitative ℓ¹ estimates for the model and its first differences.
- [ZeroScale](../PolynomialVisits/ZeroScale.lean), [VariationTransfer](../PolynomialVisits/VariationTransfer.lean), [WeightedVariation](../PolynomialVisits/WeightedVariation.lean) prove `Joint.weighted_tv` and `Joint.projected_tv` under `Joint` with a bound on the harmonic mass of the other times. No projected atom bound enters.

- [VisitWeight](../PolynomialVisits/VisitWeight.lean), [RootKernel](../PolynomialVisits/RootKernel.lean), [LagKernel](../PolynomialVisits/LagKernel.lean), [SchurRow](../PolynomialVisits/SchurRow.lean) handle all four time ranges and the diagonal, with finite uniform constants.
- [PoissonIncrement](../PolynomialVisits/PoissonIncrement.lean), [PairIndependence](../PolynomialVisits/PairIndependence.lean), [IncrementLaw](../PolynomialVisits/IncrementLaw.lean), [StepLaw](../PolynomialVisits/StepLaw.lean) derive the increment law, independence of the two vectors and the averaging identity from the two-time assumptions.
- [ProcessSpread](../PolynomialVisits/ProcessSpread.lean), [Observations](../PolynomialVisits/Observations.lean), [StepDifference](../PolynomialVisits/StepDifference.lean), [CloseVisits](../PolynomialVisits/CloseVisits.lean), [FarVisits](../PolynomialVisits/FarVisits.lean) bound the scaled covariances. [VisitBasis](../PolynomialVisits/VisitBasis.lean), [VisitRows](../PolynomialVisits/VisitRows.lean) prove `Observations.rowvis` and `Observations.visit_bessel` for the exact projected model.

## §5 and Theorem 1.2

[Whitening](../PolynomialVisits/Whitening.lean), [GaussianProduct](../PolynomialVisits/GaussianProduct.lean), [GaussianMatrix](../PolynomialVisits/GaussianMatrix.lean) establish the multivariate Gaussian integral by a positive square root and Haar change of variables. [LatticeAngles](../PolynomialVisits/LatticeAngles.lean), [Chord](../PolynomialVisits/Chord.lean), [Coercive](../PolynomialVisits/Coercive.lean) give positivity and lattice coercivity. [Characteristic](../PolynomialVisits/Characteristic.lean), [Damping](../PolynomialVisits/Damping.lean), [CubicError](../PolynomialVisits/CubicError.lean), [RadialIntegral](../PolynomialVisits/RadialIntegral.lean), [UniformFourier](../PolynomialVisits/UniformFourier.lean) control the Fourier error. [LatticeInversion](../PolynomialVisits/LatticeInversion.lean), [ProductTransform](../PolynomialVisits/ProductTransform.lean), [PoissonInversion](../PolynomialVisits/PoissonInversion.lean), [LocalGaussian](../PolynomialVisits/LocalGaussian.lean) give inversion, the uniform local theorem `pcllt` and `normalProfile_formula`.

[MovingLevels](../PolynomialVisits/MovingLevels.lean), [MarginalGaussian](../PolynomialVisits/MarginalGaussian.lean), [ScaledTransfer](../PolynomialVisits/ScaledTransfer.lean), [LocalTheorem](../PolynomialVisits/LocalTheorem.lean) prove `Joint.unweighted_levels` and `Joint.weighted_levels` with suprema inside the sums. The hypotheses include the coupling, the linearly growing model rates, the bound for atoms of the actual counts and a bound for the sum of inverse scales over the times omitted from the coupling. The projected Poisson bounds used here are provided by `poisson_bounds`.

## §§2 and 5 · Polynomial input

[DiscriminantBound](../PolynomialVisits/DiscriminantBound.lean), [ResidueRoots](../PolynomialVisits/ResidueRoots.lean), [PrimePowerRoots](../PolynomialVisits/PrimePowerRoots.lean), [LocalValuations](../PolynomialVisits/LocalValuations.lean) prove `uniform_prime_power`, invariance under translation and `local_valuations` for a uniform representative modulo a prime power.

[NormBalls](../PolynomialVisits/NormBalls.lean), [SievedMass](../PolynomialVisits/SievedMass.lean), [SquarefreeMass](../PolynomialVisits/SquarefreeMass.lean), [EulerControl](../PolynomialVisits/EulerControl.lean), [PrimeWeights](../PolynomialVisits/PrimeWeights.lean) give finite harmonic, Euler product and rational prime estimates. [IdealBalls](../PolynomialVisits/IdealBalls.lean), [RationalFibers](../PolynomialVisits/RationalFibers.lean), [IdealPrimeSets](../PolynomialVisits/IdealPrimeSets.lean), [IdealMertens](../PolynomialVisits/IdealMertens.lean), [PrimeLaw](../PolynomialVisits/PrimeLaw.lean), [DegreeOne](../PolynomialVisits/DegreeOne.lean) prove `IdealSums.degreeOne_mertens` for an arbitrary number field. [LinearFactors](../PolynomialVisits/LinearFactors.lean), [IntegralGenerator](../PolynomialVisits/IntegralGenerator.lean), [NormalizeRoots](../PolynomialVisits/NormalizeRoots.lean), [RootField](../PolynomialVisits/RootField.lean), [DisjointFactors](../PolynomialVisits/DisjointFactors.lean), [PolynomialMertens](../PolynomialVisits/PolynomialMertens.lean) prove `polynomial_mertens` over all positive real cutoffs starting at $3/2$. The factor count is the number of distinct normalized irreducible factors over the rationals.

[CutoffRates](../PolynomialVisits/CutoffRates.lean), [ArithmeticRates](../PolynomialVisits/ArithmeticRates.lean) give `modelRate_affine`, `Family.rates`, `RateError.on_grid` and `RateError.stride`, with `B` fixed and constants independent of the shifts and the endpoint.

## §2 · Relative sieve on intervals

[AlternatingBlocks](../PolynomialVisits/AlternatingBlocks.lean), [TwoProducts](../PolynomialVisits/TwoProducts.lean), [BlockCosts](../PolynomialVisits/BlockCosts.lean), [SieveModel](../PolynomialVisits/SieveModel.lean), [SieveExpansion](../PolynomialVisits/SieveExpansion.lean), [SieveRelative](../PolynomialVisits/SieveRelative.lean) establish the two-product estimate and a general relative comparison from intersection moments. [PeriodAverages](../PolynomialVisits/PeriodAverages.lean), [PeriodError](../PolynomialVisits/PeriodError.lean), [SievedInterval](../PolynomialVisits/SievedInterval.lean) give those moments for periodic base conditions and independent local periods. [SieveBands](../PolynomialVisits/SieveBands.lean), [SieveBudget](../PolynomialVisits/SieveBudget.lean), [SieveTail](../PolynomialVisits/SieveTail.lean), [SieveResult](../PolynomialVisits/SieveResult.lean), [SieveThreshold](../PolynomialVisits/SieveThreshold.lean) prove `Relative.Regime.interval`. This supplies the sieve inequality used in Lemma 2.1.

## Lemma 2.1

* [ValuationCells](../PolynomialVisits/ValuationCells.lean), [ValuationPeriods](../PolynomialVisits/ValuationPeriods.lean), [PrescribedPrimes](../PolynomialVisits/PrescribedPrimes.lean), [SievedPrimes](../PolynomialVisits/SievedPrimes.lean) give periodic densities and separate small periods, hit primes and sieving primes.
* [AdmissibleSample](../PolynomialVisits/AdmissibleSample.lean), [CellSieve](../PolynomialVisits/CellSieve.lean), [AdditionalDivisor](../PolynomialVisits/AdditionalDivisor.lean) prove `Valuations.scale_eventually`, `Scale.cell_sieve`, `Scale.cell` and `Scale.divisor_cell` for the translated interval after deleting zeros.
* [CountableMass](../PolynomialVisits/CountableMass.lean), [ResidueModel](../PolynomialVisits/ResidueModel.lean), [ExponentialTailSum](../PolynomialVisits/ExponentialTailSum.lean), [PrimeLists](../PolynomialVisits/PrimeLists.lean) give both probability laws on the full countable space, `RootLimit.exact_exp` and `Scale.relative_cell`.
* [RankinPrime](../PolynomialVisits/RankinPrime.lean), [RankinBill](../PolynomialVisits/RankinBill.lean), [RelativeTails](../PolynomialVisits/RelativeTails.lean) prove `RootLimit.total_moment` and `Scale.tails` for arbitrary subsets of primes in range.

## §2 · Conditioning

[RareCondition](../PolynomialVisits/RareCondition.lean), [ConditionMeasure](../PolynomialVisits/ConditionMeasure.lean), [ConditionalCells](../PolynomialVisits/ConditionalCells.lean) prove `Prescription.exists_cell`, `Prescription.divisor`, `Prescription.conditional_cell` and `Prescription.conditional_tail`. [ConditionScale](../PolynomialVisits/ConditionScale.lean), [Conditioning](../PolynomialVisits/Conditioning.lean) express $X=e^L$, prove `time_room`, and specialize to `Scale.freeze`, `Prescription.condition` and `Prescription.band_cell`. The latter two are (condition) and (conditionalcell).

## §3 · Coupling and stability for one family

[BlockWeight](../PolynomialVisits/BlockWeight.lean), [BlockMatch](../PolynomialVisits/BlockMatch.lean), [Saturation](../PolynomialVisits/Saturation.lean), [NestedAllocation](../PolynomialVisits/NestedAllocation.lean), [EventWeight](../PolynomialVisits/EventWeight.lean), [MatchedLaw](../PolynomialVisits/MatchedLaw.lean) prove `Matching.Nested.matching` and `Matching.Allocation.Saturated.defect` for discrete laws of equal mass. [SublistLaw](../PolynomialVisits/SublistLaw.lean), [SampleLaw](../PolynomialVisits/SampleLaw.lean), [PrimeMatching](../PolynomialVisits/PrimeMatching.lean), [CellDefect](../PolynomialVisits/CellDefect.lean), [SameShift](../PolynomialVisits/SameShift.lean) handle restriction, both marginals, and `Matched.defect`, `Prescription.mismatch` and `Prescription.sameshift`. Each of the latter estimates uses a single coupling that is chosen independently of the scores and thresholds.

## §3 · Discrepancy for one family

[PrimeIntervals](../PolynomialVisits/PrimeIntervals.lean), [EventBounds](../PolynomialVisits/EventBounds.lean), [UpperMoment](../PolynomialVisits/UpperMoment.lean), [ActualMultiplicity](../PolynomialVisits/ActualMultiplicity.lean) prove the large-prime tail (without tilting) and the deterministic volume budget. [ListDistance](../PolynomialVisits/ListDistance.lean), [DiscrepancyScale](../PolynomialVisits/DiscrepancyScale.lean), [DiscrepancyTail](../PolynomialVisits/DiscrepancyTail.lean) give `Prescription.dtail` with the original super-exponential rate up to $M^2$. [HighDistance](../PolynomialVisits/HighDistance.lean), [UniformDiscrepancy](../PolynomialVisits/UniformDiscrepancy.lean), [TailWeights](../PolynomialVisits/TailWeights.lean), [DiscrepancyMoments](../PolynomialVisits/DiscrepancyMoments.lean) prove `Prescription.all_heights`, `Prescription.exponential_moment` and `Prescription.dmoment`. The latter is (Dmoment), for every nonnegative real exponent.

## §5 · The local and product couplings

[LocalRoots](../PolynomialVisits/LocalRoots.lean), [MaximalCoupling](../PolynomialVisits/MaximalCoupling.lean), [PoissonAtoms](../PolynomialVisits/PoissonAtoms.lean), [PrimeLink](../PolynomialVisits/PrimeLink.lean) give `RootLimit.single_lower`, `Link.regular` and `Link.exceptional`. [Glue](../PolynomialVisits/Glue.lean), [ProductLink](../PolynomialVisits/ProductLink.lean), [PoissonChain](../PolynomialVisits/PoissonChain.lean) give `Matching.glue`, `combined_full` and `Matched.with_counts`. They extend any matching from §3 to the independent Poisson array while retaining both original marginals.

## §§3 and 5 · From exceptional primes to one Poisson process

[ShiftGrowth](../PolynomialVisits/ShiftGrowth.lean), [ShiftResultant](../PolynomialVisits/ShiftResultant.lean), [BadCarrier](../PolynomialVisits/BadCarrier.lean), [PoissonFailures](../PolynomialVisits/PoissonFailures.lean), [ExceptionalPrimes](../PolynomialVisits/ExceptionalPrimes.lean) prove the uniform resultant bound, both (exceptionalp) estimates and the summed errors over primes. [CountingChoice](../PolynomialVisits/CountingChoice.lean), [SingleShift](../PolynomialVisits/SingleShift.lean), [DisplacementError](../PolynomialVisits/DisplacementError.lean), [TwoEnds](../PolynomialVisits/TwoEnds.lean), [PrimeErrors](../PolynomialVisits/PrimeErrors.lean), [DisplacementSum](../PolynomialVisits/DisplacementSum.lean) establish (shiftlaw) and (shifterr) for the union of failures over all counting conventions.

[ArrayMeasure](../PolynomialVisits/ArrayMeasure.lean), [ArrayLaw](../PolynomialVisits/ArrayLaw.lean), [ArrayProcess](../PolynomialVisits/ArrayProcess.lean), [DisjointBlocks](../PolynomialVisits/DisjointBlocks.lean), [DisjointIncrements](../PolynomialVisits/DisjointIncrements.lean), [ArithmeticProcess](../PolynomialVisits/ArithmeticProcess.lean), [ArithmeticJoint](../PolynomialVisits/ArithmeticJoint.lean) pass to a probability measure, prove the exact sample marginal and both orders of the product law, then prove joint independence of disjoint increments. The theorem `Prescription.joint` supplies the full input `Joint` of the weighted estimates from the arithmetic hypotheses for every sufficiently late good subgrid. [PoissonApproximation](../PolynomialVisits/PoissonApproximation.lean) assembles Lemma 5.1 for one integer in `poisson_approximation`. The space and the underlying integers are chosen before the times and the counting conventions.

## §8 · Arithmetic weighted variation

[ShortEnd](../PolynomialVisits/ShortEnd.lean), [ArithmeticLaw](../PolynomialVisits/ArithmeticLaw.lean), [ArithmeticVariation](../PolynomialVisits/ArithmeticVariation.lean), [ArithmeticSetting](../PolynomialVisits/ArithmeticSetting.lean) prove `weightedtv` directly for the conditional finite average and any complex weight of modulus at most one. The large-parameter quantifiers are outside the choices of shifts, grid, interval, prescription and weight. In `Setting` the left endpoint is included in each shift, as justified by `ShiftBound.translate`. The hypotheses permit arbitrary interval length above the lower bound, provided the polynomial values are bounded on the sample.

## §3 · Arithmetic deviations and actual moments

[HitTest](../PolynomialVisits/HitTest.lean), [RepeatedHits](../PolynomialVisits/RepeatedHits.lean), [MomentTransfer](../PolynomialVisits/MomentTransfer.lean), [CoordinateMoment](../PolynomialVisits/CoordinateMoment.lean), [CoordinateTransfer](../PolynomialVisits/CoordinateTransfer.lean), [ArithmeticMean](../PolynomialVisits/ArithmeticMean.lean), [ArithmeticExponential](../PolynomialVisits/ArithmeticExponential.lean), [MomentVector](../PolynomialVisits/MomentVector.lean), [QuadraticTail](../PolynomialVisits/QuadraticTail.lean), [ArithmeticConcentration](../PolynomialVisits/ArithmeticConcentration.lean), [EmpiricalDistribution](../PolynomialVisits/EmpiricalDistribution.lean), [ArithmeticEntropy](../PolynomialVisits/ArithmeticEntropy.lean) prove `actual_moments` without pairwise coprimality. The hypotheses on the values, interval, and admissibility of the prescription remain explicit. Apply `Matching.Quadratic.tail` or `scaled_power` for the deviation bound or a moment of arbitrary positive order. `Prescription.actualmom` gives the fourth moment of the original Euclidean norm. `frequency_matched`, `Prescription.frequency_fourth` and `WithCounts.lawGrid_eq` connect the finite average to the entropy argument. `Prescription.entropy_of_peak` reduces Theorem 1.1 to a bound on the largest atom on the specified grid with no further probabilistic inputs.

## §3 and Theorem 1.1

[FiniteInversion](../PolynomialVisits/FiniteInversion.lean), [TwoMasses](../PolynomialVisits/TwoMasses.lean), [ProductDecay](../PolynomialVisits/ProductDecay.lean), [ProductPeak](../PolynomialVisits/ProductPeak.lean), [SmoothingGain](../PolynomialVisits/SmoothingGain.lean), [AvailableMass](../PolynomialVisits/AvailableMass.lean), [PrimeSpread](../PolynomialVisits/PrimeSpread.lean), [CellSmoothing](../PolynomialVisits/CellSmoothing.lean), [PrimeTilts](../PolynomialVisits/PrimeTilts.lean), [BillPeak](../PolynomialVisits/BillPeak.lean), [TailPrices](../PolynomialVisits/TailPrices.lean) prove the local product estimate `Spread.peak` and (atoma), (atomb), (atomc) at zero. The last includes the extra local restriction at the full model level. [LocalDefect](../PolynomialVisits/LocalDefect.lean), [ShiftBox](../PolynomialVisits/ShiftBox.lean), [BadLevel](../PolynomialVisits/BadLevel.lean), [ModelLevel](../PolynomialVisits/ModelLevel.lean), [AbsorbPolynomial](../PolynomialVisits/AbsorbPolynomial.lean), [DiscrepancySlice](../PolynomialVisits/DiscrepancySlice.lean), [IntegerTails](../PolynomialVisits/IntegerTails.lean), [ActualPeak](../PolynomialVisits/ActualPeak.lean), [EntropyLaw](../PolynomialVisits/EntropyLaw.lean) prove `Prescription.model_local`, `Prescription.integer_level` and the arithmetic peak `Prescription.actual_peak` for every surjective lattice map. The hypotheses on `l` follow from `lifts_of_surjective`. Apply `Valuations.entropy` with the finite sample hypotheses `Setting` and the given polynomials. The two forms of the grid use the disjunction in its statement, with `RelativelyPrime.carrier` supplying a bounded carrier for bounded resultants. The result `EntropyOn` includes finiteness, the sum of relative entropies, the sum of squared total variations and the exception count.

## §§7–8 on the arithmetic sample

[ProjectedLaw](../PolynomialVisits/ProjectedLaw.lean), [GridPeak](../PolynomialVisits/GridPeak.lean), [LocalLaws](../PolynomialVisits/LocalLaws.lean), [IntegerTransfer](../PolynomialVisits/IntegerTransfer.lean) give `Valuations.local_laws`, the full local upper estimates in Theorem 1.2, and `Prescription.level_transfer`, the three coupling estimates (weightl2), (transfer) and (visittransfer). Use `α = 0` for the integer grid. For the translated grid the counts are at j + α and the scaling, weights, centering and Gaussian profiles in this statement are at j. For optimality see `Blocks.optimality` below.

[SteinRates](../PolynomialVisits/SteinRates.lean), [SteinData](../PolynomialVisits/SteinData.lean), [SteinComparison](../PolynomialVisits/SteinComparison.lean), [SteinLaw](../PolynomialVisits/SteinLaw.lean), [ProjectedError](../PolynomialVisits/ProjectedError.lean) give `Valuations.stein_law` and `Valuations.unwl2` for arbitrary surjective projections. The test in `SteinOn` is bounded on the sample and common to all indices. Its two conclusions are for the discrete difference of the error at the nominal rates and the Stein operator on the weighted law, respectively. `ErrorOn` treats the unweighted law with the empirical means. Each sum uses `lawCost`, including both the squared variation norm and the rescaled squared ℓ² norm.

### Theorem 1.2, upper bounds for arbitrary independent families

[ImageCoordinates](../PolynomialVisits/ImageCoordinates.lean), [Resample](../PolynomialVisits/Resample.lean), [BlockCondition](../PolynomialVisits/BlockCondition.lean), [BlockRank](../PolynomialVisits/BlockRank.lean), [BlockProjection](../PolynomialVisits/BlockProjection.lean), [ProductIndependence](../PolynomialVisits/ProductIndependence.lean), [ProductCounts](../PolynomialVisits/ProductCounts.lean), [ProductShift](../PolynomialVisits/ProductShift.lean), [ProductUniform](../PolynomialVisits/ProductUniform.lean), [BlockData](../PolynomialVisits/BlockData.lean), [BlockSpace](../PolynomialVisits/BlockSpace.lean), [BlockConstants](../PolynomialVisits/BlockConstants.lean), [BlockJoint](../PolynomialVisits/BlockJoint.lean), [BlockPeak](../PolynomialVisits/BlockPeak.lean), [UniformFrequency](../PolynomialVisits/UniformFrequency.lean), [BlockWindow](../PolynomialVisits/BlockWindow.lean), [BlockGaps](../PolynomialVisits/BlockGaps.lean), [BlockLocal](../PolynomialVisits/BlockLocal.lean), [BlockTransfer](../PolynomialVisits/BlockTransfer.lean).

`projection_scheme`, `Blocks.peak_bound`, `Blocks.Prepared.level_transfer` and `Blocks.local_laws` prove the mixed-projection peak bound, (weightl2), (transfer), (visittransfer) and both upper bounds with constants uniform in the finite samples, levels and tests. The joint law uses the actual finite sets of integers. The output dimension is any positive integer. The lower bound uses the central visit test in `Blocks.optimality`.

### Theorems 1.1 and 7.2, arbitrary independent families

[BlockMass](../PolynomialVisits/BlockMass.lean), [BlockMoments](../PolynomialVisits/BlockMoments.lean), [BlockEntropy](../PolynomialVisits/BlockEntropy.lean), [BlockRates](../PolynomialVisits/BlockRates.lean), [BlockStein](../PolynomialVisits/BlockStein.lean), [BlockDensity](../PolynomialVisits/BlockDensity.lean), [BlockEstimates](../PolynomialVisits/BlockEstimates.lean), [BlockVariation](../PolynomialVisits/BlockVariation.lean).

`Blocks.Prepared.finite_law` gives the counting interpretation. `Blocks.entropy` proves finiteness, the summed relative entropy, the comparison with squared total variations and the exception bound. `Blocks.stein_law` proves both sums of Theorem 7.2. `Blocks.unwl2` also controls squared variation. `Blocks.weightedtv` includes the entire translated grid.

### Lemma 5.1 on independent blocks

[ProductLaw](../PolynomialVisits/ProductLaw.lean), [BlockRadius](../PolynomialVisits/BlockRadius.lean), [BlockEvents](../PolynomialVisits/BlockEvents.lean), [BlockProcess](../PolynomialVisits/BlockProcess.lean), [BlockApproximation](../PolynomialVisits/BlockApproximation.lean).

`Blocks.poisson_approximation` constructs one product space. `Blocks.Approximation` includes the finite sample, the exact marginal rates, independence on all disjoint real intervals, the common shift, (shiftlaw), (shifterr) and the large-cutoff bound. The shift does not depend on the observation time.

### Theorem 11.1

[ScalarLocal](../PolynomialVisits/ScalarLocal.lean), [ScalarError](../PolynomialVisits/ScalarError.lean), [SignCells](../PolynomialVisits/SignCells.lean), [BothSigns](../PolynomialVisits/BothSigns.lean), [SignProfile](../PolynomialVisits/SignProfile.lean), [SignInterval](../PolynomialVisits/SignInterval.lean), [SignSetting](../PolynomialVisits/SignSetting.lean), [PrimeSigns](../PolynomialVisits/PrimeSigns.lean), [SmallSign](../PolynomialVisits/SmallSign.lean).

`Signs.small_sign` proves (bothsigns), (profile) and (frequency) on every sufficiently large dyadic interval, for arbitrary bounded complex tests. `false` designates the positive sign. `Signs.low_add` checks the decomposition into small and large factors against Mathlib's total count with multiplicity. `Signs.full_square` treats the Möbius option.

### Corollary 1.4

[ChowlaLevel](../PolynomialVisits/ChowlaLevel.lean), [ParityIndices](../PolynomialVisits/ParityIndices.lean), [ChowlaCriterion](../PolynomialVisits/ChowlaCriterion.lean).

`Signs.chowla_on` uses `BothParities` and `PositiveBound`. `Signs.chowla` is the full-index case. Both conclude the little-o estimate on the actual Mathlib Liouville function of `n²+1`. `Signs.positiveEvent` uses valuations above and below the real cutoff.

### Frequency estimates in §11

[ScalarStein](../PolynomialVisits/ScalarStein.lean), [ParityMultiplier](../PolynomialVisits/ParityMultiplier.lean), [ParityBand](../PolynomialVisits/ParityBand.lean).

`Signs.strong_frequency` gives (steinsign) and (strongfreq). `Signs.parity_band` gives (band). The input is Theorem 7.2 on the exact integer sample with a fresh proof of the truncation boundary at zero.

### Occupation moments in §9

[GapIndex](../PolynomialVisits/GapIndex.lean), [ArrivalLaw](../PolynomialVisits/ArrivalLaw.lean), [BlockWalk](../PolynomialVisits/BlockWalk.lean) and [StepGaussian](../PolynomialVisits/StepGaussian.lean) give the law of each string of observations. The first interval starts at the empty band. `Blocks.Prepared.walk` supplies joint independence, `Occupation.Walk.factor` the product, and `Occupation.step_gaussian` the error bound on each gap.

[OrderedProduct](../PolynomialVisits/OrderedProduct.lean), [WeightedVisits](../PolynomialVisits/WeightedVisits.lean) and [OccupationBound](../PolynomialVisits/OccupationBound.lean) give the exact sum over gaps in `Occupation.factorial_moment`, a quantitative bound for the repeated times in `Occupation.factorial_error` and the model estimate in `Occupation.Kernel.abs_moment` for all deterministic targets and bounded real weights.

### Simplex volumes in §9

[GapMesh](../PolynomialVisits/GapMesh.lean), [SquareMesh](../PolynomialVisits/SquareMesh.lean), [LogMesh](../PolynomialVisits/LogMesh.lean), [GapVolume](../PolynomialVisits/GapVolume.lean) and [SimplexLimit](../PolynomialVisits/SimplexLimit.lean) prove the exact cell identities and the two limits for the sum in (sumgaps). `Occupation.Region.weighted_limit` allows bounded integrands of all the gaps with an almost everywhere limit in the new coordinates. `Occupation.simplex_mass` gives both constants at arbitrary order, and `Occupation.mass_asymptotic` gives the asymptotics of J.

### Central model limits in §9

[ChainLimit](../PolynomialVisits/ChainLimit.lean), [GaussianWalk](../PolynomialVisits/GaussianWalk.lean) and [ModelCentral](../PolynomialVisits/ModelCentral.lean) prove the central case of (sumgaps) and the limiting moments on varying spaces. `Occupation.central_moment` uses √T or log(T+1), and `Occupation.ratio_moment` uses J. The target can vary with the entire row, subject only to a common bound for its distance from the linear drift.

[Excess](../PolynomialVisits/Excess.lean) and [UniformExcess](../PolynomialVisits/UniformExcess.lean) give `Occupation.uniform_surplus`, a strictly positive lower bound for the model expectation in (positive). The bound is uniform over all horizons beyond a fixed threshold and all sampling spaces satisfying the same Gaussian and peak estimates.

### Optimality in Theorem 1.2

[CountTransfer](../PolynomialVisits/CountTransfer.lean) and [ExcessTest](../PolynomialVisits/ExcessTest.lean) transfer the positive part by the L¹ estimate, and prove the exact finite identity preceding the limit in (positive). [DualWeight](../PolynomialVisits/DualWeight.lean) rules out any divergent multiplier. [BlockTargets](../PolynomialVisits/BlockTargets.lean) and [BlockOptimal](../PolynomialVisits/BlockOptimal.lean) specialize the argument to the sampled integers.

`Blocks.optimality` proves that for any prescribed bound, the weighted sum exceeds it at the **central level alone** for all sufficiently large horizons T ≤ M and large L. The explicit test `Blocks.centralTest` depends on the sampled integers, with no reference to auxiliary Poisson variables, and is the same at every threshold. `Blocks.centralTest_le` checks its modulus. This completes the two sharpness claims in addition to the upper bounds in `Blocks.local_laws`.

### Uniform moment bounds for the integer samples

[LateTimes](../PolynomialVisits/LateTimes.lean), [RareTimes](../PolynomialVisits/RareTimes.lean), [RandomLevel](../PolynomialVisits/RandomLevel.lean) and [OccupationTransfer](../PolynomialVisits/OccupationTransfer.lean) give the comparison for arbitrary targets including a shift dependent on all observations. [BlockOccupation](../PolynomialVisits/BlockOccupation.lean) proves the arithmetic half of (visitmoment). `Blocks.visit_moment` bounds the actual finite sample mean of each power of the count divided by J, with one function of the order for all targets and time limits.

### Central arithmetic limits in Theorem 1.3

[MomentComparison](../PolynomialVisits/MomentComparison.lean) and [BlockComparison](../PolynomialVisits/BlockComparison.lean) give `Blocks.moment_comparison`, with a quantitative error on each normalized moment for all choices of levels.

[UniformMoment](../PolynomialVisits/UniformMoment.lean) and [BlockCentral](../PolynomialVisits/BlockCentral.lean) give `Blocks.central_uniform` and `Blocks.central_moments`. For each q the arithmetic moment of the count divided by J converges to q! c_V^q times π^(q/2)/(2^q Γ(1+q/2)) in dimension one and to q! c_V^q in dimension two. Both L and T tend to infinity and T ≤ M. All other data in a row can vary subject to the given sample and target bounds.

### Distributional convergence for the central targets

[FourierTaylor](../PolynomialVisits/FourierTaylor.lean), [FourierBounds](../PolynomialVisits/FourierBounds.lean) and [FourierMethod](../PolynomialVisits/FourierMethod.lean) give a method of moments for sequences of probability laws. A Taylor estimate for the weighted characteristic functions propagates convergence from frequency zero to every fixed frequency in finitely many steps. The continuity theorem then gives weak convergence. The nonnegative version only requires a factorial bound for the limiting moments.

[HalfGaussian](../PolynomialVisits/HalfGaussian.lean), [GammaPower](../PolynomialVisits/GammaPower.lean), [Empirical](../PolynomialVisits/Empirical.lean), [PlanarScale](../PolynomialVisits/PlanarScale.lean) and [BlockLimits](../PolynomialVisits/BlockLimits.lean) identify the actual probability laws. The pairs `Blocks.line_moments` and `Blocks.line_limit`, `Blocks.plane_moments` and `Blocks.plane_limit` use precisely √T and c_V log T. The conclusions are the absolute value of a standard normal divided by √det V and the mean-one exponential, respectively.

### Scales at records and changes of target in §10

[RecordGap](../PolynomialVisits/RecordGap.lean) and [RecordScale](../PolynomialVisits/RecordScale.lean) show that the logarithmic height of each time is the running maximum of the gap coordinates in the limit. [CurveVariation](../PolynomialVisits/CurveVariation.lean), [CurveSeparation](../PolynomialVisits/CurveSeparation.lean) and [CurveShift](../PolynomialVisits/CurveShift.lean) treat every finite set of positive exponents up to and including 1/2. [MovingTarget](../PolynomialVisits/MovingTarget.lean) allows a changing bounded rounding error.

[GaussianShape](../PolynomialVisits/GaussianShape.lean), [MovingGaussian](../PolynomialVisits/MovingGaussian.lean) and [RegularGaps](../PolynomialVisits/RegularGaps.lean) give the three transition regimes in `Occupation.moving_gaussian`. After removing the central density, the limits are the Gaussian weight at a record, one at an admissible short switch, and zero otherwise. Threshold hyperplanes and exceptional sets for the time tests are null.

### Simultaneous test moments in the walk model

[VisitWord](../PolynomialVisits/VisitWord.lean) and [WordMoment](../PolynomialVisits/WordMoment.lean) sum all the weights at each time before controlling the contribution of coincident times. [TimeTest](../PolynomialVisits/TimeTest.lean) and [RecordWeight](../PolynomialVisits/RecordWeight.lean) define `Probe`, the record integral `recordCoeff` and the limiting moments `recordMoment`. The coefficient at order q is bounded by (number of targets times the common bound for the tests)^q.

[WordLimit](../PolynomialVisits/WordLimit.lean) and [ModelCurves](../PolynomialVisits/ModelCurves.lean) prove `Occupation.curve_moment` and `Occupation.curve_ratio`. For each q the q-th moment of the sum of tested counts on the model, normalized by J, tends to c_V^q times the indicated record moment.

### Record formula on the arithmetic sample

[CombinedPrice](../PolynomialVisits/CombinedPrice.lean), [CombinedTransfer](../PolynomialVisits/CombinedTransfer.lean) and [BlockMixture](../PolynomialVisits/BlockMixture.lean) extend the comparison to all the tested targets at once. [UniformCurves](../PolynomialVisits/UniformCurves.lean) and [BlockCurves](../PolynomialVisits/BlockCurves.lean) give `Blocks.curve_moments`. At every order q, the moment of the arithmetic sum of integrals against the tests, with the normalization c_V log T of (measure), tends to q! times the sum over words of their record integrals on the unit cube.

### Evaluating the record integrals

[RecordCube](../PolynomialVisits/RecordCube.lean), [RecordAppend](../PolynomialVisits/RecordAppend.lean), [LastRecord](../PolynomialVisits/LastRecord.lean), [RecordPieces](../PolynomialVisits/RecordPieces.lean), [TerminalOperator](../PolynomialVisits/TerminalOperator.lean) and [RecordRecursion](../PolynomialVisits/RecordRecursion.lean) prove `Occupation.ending_step`. Appending a record integrates the preceding word over a smaller cube. Appending a nonrecord gives a length factor u K_ab where u is the preceding record height. Both cases are exact equalities, including the first letter.

### Gamma law in Theorem 1.3

[OneCurve](../PolynomialVisits/OneCurve.lean) solves the recurrence with terminal test u^r. The q-th record moment for a single curve is Γ(ρ+q)/Γ(ρ). [BlockGamma](../PolynomialVisits/BlockGamma.lean) proves `Blocks.gamma_moments` and `Blocks.gamma_limit` for the full single-curve expansion of §10. The specialization `Blocks.displaced_limit` uses exactly jm + ⌊√j x⌋ coordinate by coordinate.

### Summing the recurrence

[Volterra](../PolynomialVisits/Volterra.lean), [RecordSeries](../PolynomialVisits/RecordSeries.lean) and [SeriesSolution](../PolynomialVisits/SeriesSolution.lean) prove `Occupation.series_solution`. For a bounded measurable solution L of L = 1 + z u K H L, the generating series near zero equals the exponential of the integral of z times ∑ c_a h_a L_a.

### Laplace limits for separated targets

[TightFamilies](../PolynomialVisits/TightFamilies.lean), [NegativeSeries](../PolynomialVisits/NegativeSeries.lean), [LaplaceLimit](../PolynomialVisits/LaplaceLimit.lean) and [RecordLaplace](../PolynomialVisits/RecordLaplace.lean) give the transform criterion `Occupation.laplace_all`. It needs no uniform positive exponential moment of the approximating laws. [ScalarResolvent](../PolynomialVisits/ScalarResolvent.lean), [DiagonalLaplace](../PolynomialVisits/DiagonalLaplace.lean) and [GammaProduct](../PolynomialVisits/GammaProduct.lean) identify the transform of any nonnegative linear combination in the separated case and prove the same formula for the product gamma law.

### Independence in Theorem 1.3

[BlockTotals](../PolynomialVisits/BlockTotals.lean) proves `Blocks.displaced_joint` for the floor targets and `Blocks.independent_totals` for any curves having distinct leading displacements. The empirical product-space variable is evaluated on one integer sample. Its limit is the product measure of the unit-scale gamma laws with shapes determined by the diffusion matrix. The convergence criterion is `Occupation.vector_limit` in [VectorTests](../PolynomialVisits/VectorTests.lean). [JointMethod](../PolynomialVisits/JointMethod.lean) derives it from tightness and approximation on the one-point compactification.

### Laplace functional of the joint visits

[OverlapForm](../PolynomialVisits/OverlapForm.lean) proves `Occupation.overlap_form`. [ResolventForm](../PolynomialVisits/ResolventForm.lean) proves `weighted_unit`, [ResolventBox](../PolynomialVisits/ResolventBox.lean) proves `inverse_analytic`, and [ResolventEquation](../PolynomialVisits/ResolventEquation.lean) identifies the response with the ordinary matrix inverse applied to the vector of ones. [ResolventLimit](../PolynomialVisits/ResolventLimit.lean) gives `Occupation.transform_limit`. Finally [BlockLaplace](../PolynomialVisits/BlockLaplace.lean) proves `Blocks.curve_transform`, the full formula (laplace) for the arithmetic average. We write a single matrix for all labels with zero entries between groups.

### Random measures in the weak topology

[TimeMeasures](../PolynomialVisits/TimeMeasures.lean) defines `Occupation.visitMeasure` as the actual finite sum of weighted Dirac masses. [BlockMeasures](../PolynomialVisits/BlockMeasures.lean) proves `Blocks.measure_limit`, joint weak convergence of their empirical laws in the space of vectors of finite measures on the closed unit interval. The limit has the claimed Laplace functional on continuous tests. [MeasureTests](../PolynomialVisits/MeasureTests.lean) proves tightness and separation criteria on this space.

### Mixed moments and step functions

[BlockProducts](../PolynomialVisits/BlockProducts.lean) proves `Blocks.joint_moments` and `Blocks.limiting_transform` at every probe, including step functions. [TruncatedMean](../PolynomialVisits/TruncatedMean.lean) identifies the limiting expectations of continuous nonnegative tests with a second moment bound. [TimeEnvelopes](../PolynomialVisits/TimeEnvelopes.lean) and [EnvelopeLimit](../PolynomialVisits/EnvelopeLimit.lean) extend them to functions continuous almost everywhere. [ProbeProducts](../PolynomialVisits/ProbeProducts.lean) then gives joint moments by polarization.

### Theorem 10.1 and disjoint time windows

[BlockIndependence](../PolynomialVisits/BlockIndependence.lean) assembles `Blocks.moving_visits`, including the independence of the full random measure vectors grouped by their leading displacements. `Blocks.disjoint_times` gives independence of all the restrictions to disjoint intervals. [ProductTests](../PolynomialVisits/ProductTests.lean) proves a general independence criterion. [SplitResponse](../PolynomialVisits/SplitResponse.lean) gives factorization of (laplace) for a family of probes with no interaction. [IndependentPortions](../PolynomialVisits/IndependentPortions.lean) specializes the criterion to restrictions.

### Further consequences in §10

[TimeIncrement](../PolynomialVisits/TimeIncrement.lean) and `Blocks.time_increment` in [BlockCovariance](../PolynomialVisits/BlockCovariance.lean) prove (incrementlaw) for one target among any number of others. [QuadraticResponse](../PolynomialVisits/QuadraticResponse.lean) evaluates the degree-two recursion and [MassCovariance](../PolynomialVisits/MassCovariance.lean) computes the covariance in the limiting law. `Blocks.group_totals`, `Blocks.same_totals` and `Blocks.correlation_limit` in [BlockCorrelation](../PolynomialVisits/BlockCorrelation.lean) give the formulas and convergence of the covariance and the normalized correlation on the integer rows.

### Exponential changes of law in §3

[TiltedTail](../PolynomialVisits/TiltedTail.lean) and [TiltedLaw](../PolynomialVisits/TiltedLaw.lean) give the one-prime law and a two-sided bound for its log normalizer even at exceptional primes. [TiltedPower](../PolynomialVisits/TiltedPower.lean) gives the second change of density used for the Rankin bound. [LinearBias](../PolynomialVisits/LinearBias.lean) treats the positive parts on the coordinates counted with multiplicity. In [BiasedLists](../PolynomialVisits/BiasedLists.lean), `Valuations.Admitted.mgf` and `potential_proj` identify the exponential of the sum of local cumulants with the moment generating function of the projected count. [TiltMargin](../PolynomialVisits/TiltMargin.lean) proves uniformity on the full compact region (region) and controls both additional tilts under a single margin condition.

### Tilted local bounds for one integer in §3

[BiasedPeak](../PolynomialVisits/BiasedPeak.lean) and [BiasedAtoms](../PolynomialVisits/BiasedAtoms.lean) give (atoma)–(atomc) after the change of law. [WeightedFibres](../PolynomialVisits/WeightedFibres.lean), [BiasedPlan](../PolynomialVisits/BiasedPlan.lean) and [TiltedDefect](../PolynomialVisits/TiltedDefect.lean) lift the change from the model marginal to the original sample space and control the selected defect; the lower primes alone are charged inside the defect calculation. [TiltedModel](../PolynomialVisits/TiltedModel.lean) and [TiltLoss](../PolynomialVisits/TiltLoss.lean) absorb the upper part of the change of measure. [ArithmeticTilt](../PolynomialVisits/ArithmeticTilt.lean) relates the actual exponential weight to that of the model on each shell. [TiltedSlice](../PolynomialVisits/TiltedSlice.lean) and [TiltedLate](../PolynomialVisits/TiltedLate.lean) treat the two ranges. The two inequalities in (tiltlocal) are `Valuations.Prescription.model_tiltlocal` and `actual_tiltlocal` in [ProjectedTilts](../PolynomialVisits/ProjectedTilts.lean).

### Proposition 3.1 for independent families

[FactorWeights](../PolynomialVisits/FactorWeights.lean) and [WeightedLevels](../PolynomialVisits/WeightedLevels.lean) extend the quotient argument to nonnegative measures of arbitrary finite mass. [PlanProduct](../PolynomialVisits/PlanProduct.lean) identifies the product of matchings as a marginal of the coupling used in the other sections. [BlockTilt](../PolynomialVisits/BlockTilt.lean) factors the tilt, [TiltThreshold](../PolynomialVisits/TiltThreshold.lean) and [BlockThreshold](../PolynomialVisits/BlockThreshold.lean) supply the common time threshold. [BlockFibreTilt](../PolynomialVisits/BlockFibreTilt.lean), [BlockDifference](../PolynomialVisits/BlockDifference.lean), [BlockLate](../PolynomialVisits/BlockLate.lean) and [BlockLevel](../PolynomialVisits/BlockLevel.lean) give the estimates and identify the generating function. [UniformTilt](../PolynomialVisits/UniformTilt.lean), `Blocks.one_coupling`, collects all the assertions, including the full lattice at zero and the arithmetic range in Euclidean norm.

### A single weighted divisor (§4)

[PriceSelection](../PolynomialVisits/PriceSelection.lean) proves `select_weighted` by removing an item with at least the mean ratio of value to cost. It handles arbitrary nonnegative values. [SelectedPowers](../PolynomialVisits/SelectedPowers.lean) bounds the total logarithm by the sum of the logarithms of the nonzero polynomial values and chooses a divisor with bounded logarithm. [DivisorEuler](../PolynomialVisits/DivisorEuler.lean) and [DivisorMean](../PolynomialVisits/DivisorMean.lean) sum the divisor estimate over the selected prime powers. [SelectedMoment](../PolynomialVisits/SelectedMoment.lean), `Prescription.selected_moment`, gives the exponential bound on the conditioned arithmetic sample for a mixture of the two counting conventions.

### Beyond the quadratic discrepancy cutoff (§4)

[TwoMeans](../PolynomialVisits/TwoMeans.lean) gives bounds for both exponential moments. [ProductMeans](../PolynomialVisits/ProductMeans.lean) gives a joint exponential moment for the full discrepancy `totalD` and [DeeperTilts](../PolynomialVisits/DeeperTilts.lean) handles powers q > 1 of both normalized exponentials. [FractionalLoss](../PolynomialVisits/FractionalLoss.lean) uses a deterministic two-case bound and sums it before taking the limit. [RareTilts](../PolynomialVisits/RareTilts.lean) proves `Prepared.rare_moment` with the factor 1+D on the entire exceptional event and `Prepared.all_levels` with no size restriction on k, under the explicit margin `Deeper`.

### Logarithmic comparison and uniformity (§4)

[EntropyTilt](../PolynomialVisits/EntropyTilt.lean) proves a comparison of the two log normalizing constants by tangent inequalities. [MeanTilt](../PolynomialVisits/MeanTilt.lean) bounds the two weighted first moments of D by applying the unrestricted fibre bound to the zero-dimensional projection, then using the exceptional-set estimate. [ExponentialRoom](../PolynomialVisits/ExponentialRoom.lean) obtains a uniform margin on compact sets. [LogTransform](../PolynomialVisits/LogTransform.lean), `Blocks.exponential_laws`, proves the first two assertions of Proposition 4.2 for every independent sample in the paper. The comparison is O(‖y‖), including at zero. The Gaussian atom estimate is a separate assertion.

### Gaussian bound in Proposition 4.2

[CumulantBound](../PolynomialVisits/CumulantBound.lean) estimates the joint transform by a finite sum of scalar transforms without assuming independence inside a single polynomial family. [TransformBall](../PolynomialVisits/TransformBall.lean) gives an explicit ball contained in the enlarged domain. [GaussDirection](../PolynomialVisits/GaussDirection.lean) chooses a tilt in the direction of the displacement. [GaussianAtom](../PolynomialVisits/GaussianAtom.lean), `Blocks.gaussian_tail`, proves (gausstail), including t^(−d/2), for the Euclidean displacement from the projected slope times t.

### Tilted model at one prime (§§4 and 8)

[HitProjection](../PolynomialVisits/HitProjection.lean) recovers the first-hit probability by using the finite local test at 0 and 2. [LocalRemainder](../PolynomialVisits/LocalRemainder.lean), [LocalEnvelope](../PolynomialVisits/LocalEnvelope.lean) and [LocalTests](../PolynomialVisits/LocalTests.lean) compare observables of arbitrary fixed polynomial growth with their first-occurrence terms. [WaveMoment](../PolynomialVisits/WaveMoment.lean), [LocalOscillation](../PolynomialVisits/LocalOscillation.lean) and [LocalChar](../PolynomialVisits/LocalChar.lean) prove the second-order characteristic function estimate `Inside.site_comparison` under the real tilt.

### Characteristic functions for one time and for increments (§§4 and 8)

[SitePairs](../PolynomialVisits/SitePairs.lean) and [DampedProducts](../PolynomialVisits/DampedProducts.lean) use the mass at zero and the single hits to retain damping in a telescoping product. [PrimePool](../PolynomialVisits/PrimePool.lean), [PoolNormal](../PolynomialVisits/PoolNormal.lean) and [BlockPools](../PolynomialVisits/BlockPools.lean) prove `Blocks.Pools.normal` and `Blocks.Pools.drift`. For a duration τ the approximant has the exact mean phase, with the nominal variance τΨ″. Its error has a Gaussian factor times O(w‖y‖²+τ‖y‖³) throughout the fundamental cube. The drift error is O(w‖y‖). [CharProducts](../PolynomialVisits/CharProducts.lean) and [SliceCharacter](../PolynomialVisits/SliceCharacter.lean) identify the product with the actual characteristic function under the model tilt, including when the observable is an increment on a sublist. [PoolDuration](../PolynomialVisits/PoolDuration.lean) and [PoolAssembly](../PolynomialVisits/PoolAssembly.lean) supply the arithmetic estimates with w = 1+log(2+τ) for a full range and w = 1 for either type of range with bounded exceptional sum.

### Relative error in (localmodel)

[MassInversion](../PolynomialVisits/MassInversion.lean) gives scaled Fourier inversion for countable laws. [FourierControl](../PolynomialVisits/FourierControl.lean) and [RealFourier](../PolynomialVisits/RealFourier.lean) prove the uniform local theorem, including a free phase error at the saddle. [SmoothAtoms](../PolynomialVisits/SmoothAtoms.lean) gives the maximum and translation bounds in arbitrary dimension. [FourierRanges](../PolynomialVisits/FourierRanges.lean) applies these results to the arithmetic prime ranges. [SaddleData](../PolynomialVisits/SaddleData.lean) defines the weight of the paper and proves positivity and the uniform bound on the denominator factor over compact sets. [SaddleLimit](../PolynomialVisits/SaddleLimit.lean), `Blocks.Prepared.saddle_atom`, proves the relative O(t⁻¹ᐟ²) error at every saddle with the true full log transform K, including the primes dividing the resultants.

### Two-sided bounds and the boundary of an arbitrary finite window (§4)

[LatticeBoundary](../PolynomialVisits/LatticeBoundary.lean), [LevelDistance](../PolynomialVisits/LevelDistance.lean), [BoundarySlice](../PolynomialVisits/BoundarySlice.lean) and [BoundaryTransfer](../PolynomialVisits/BoundaryTransfer.lean) find a lattice boundary point and sum the probability of reaching it, keeping the contribution from D > t². [SaddleComparison](../PolynomialVisits/SaddleComparison.lean) and [SaddleShifts](../PolynomialVisits/SaddleShifts.lean) supply the model and arithmetic estimates. [UniformSaddle](../PolynomialVisits/UniformSaddle.lean) proves `Blocks.uniform_saddle`, `WindowLaw.individual` and `WindowLaw.boundary`. These give (localmodel), (twosides) and (boundary) uniformly over the compact set, with one constant for all finite windows. The neighborhood in (twosides) is an explicit cube in the lattice.

### Lattice boxes and local inversion (§4)

[IntegerEvents](../PolynomialVisits/IntegerEvents.lean) connects arithmetic events under the coupling to the explicit frequency on the finite product of conditioned integer samples. [FaceBound](../PolynomialVisits/FaceBound.lean) bounds the mass of each face of a box by discrete summation by parts. [BoxWeights](../PolynomialVisits/BoxWeights.lean) uses translations of the tilted law to bound the change in weight between adjacent lattice levels. [SaddleDerivative](../PolynomialVisits/SaddleDerivative.lean) identifies the first two derivatives of Ψ. [SaddleInverse](../PolynomialVisits/SaddleInverse.lean) proves uniqueness and constructs a local inverse to the gradient. [ModerateWindows](../PolynomialVisits/ModerateWindows.lean), `Blocks.WindowLaw.moderate`, proves (mod) with an explicit relative error linear in η, t⁻¹ᐟ² and the sum of the reciprocal side lengths.

### Theorem 4.1, including the nominal weight

[SmallPotential](../PolynomialVisits/SmallPotential.lean), [SmallBase](../PolynomialVisits/SmallBase.lean), [SmallLog](../PolynomialVisits/SmallLog.lean) and [PoolLog](../PolynomialVisits/PoolLog.lean) distinguish the linear contribution of high powers from the quadratic contribution of collisions. [PressureBound](../PolynomialVisits/PressureBound.lean) sums the resulting bounds for the log transform. [ReplaceWeights](../PolynomialVisits/ReplaceWeights.lean), [NominalBox](../PolynomialVisits/NominalBox.lean) and [WindowEstimates](../PolynomialVisits/WindowEstimates.lean) give the relative cost of using tΨ in the weight. [Windows](../PolynomialVisits/Windows.lean), `Blocks.windows`, assembles the estimates from the polynomial family and sample hypotheses with one coupling for all the eligible times. The condition on exceptional primes is expressed by `Covered`. It suffices to bound the reciprocal sum for each carrier on the active range.

### First visits and signed second moments (§8)

[History](../PolynomialVisits/History.lean) and [PathIncrements](../PolynomialVisits/PathIncrements.lean) prove independence of each future model increment from its whole past, by splitting all the prime lists in the original coupling. [HitWindow](../PolynomialVisits/HitWindow.lean), `Short.Model.any_visit`, uses the hypotheses in [ShortModel](../PolynomialVisits/ShortModel.lean). [ResponseEnergy](../PolynomialVisits/ResponseEnergy.lean) gives the second moment in the paper. [Curvature](../PolynomialVisits/Curvature.lean), [DoubleDifference](../PolynomialVisits/DoubleDifference.lean) and [FixedResponse](../PolynomialVisits/FixedResponse.lean) give a stronger estimate under the second-difference bound.

### A random displacement on one common path (§8)

[PathHops](../PolynomialVisits/PathHops.lean), `Short.Regular.chain`, allows any integer displacement chosen after seeing the entire path. [RadiusChoice](../PolynomialVisits/RadiusChoice.lean) and [RadiusTail](../PolynomialVisits/RadiusTail.lean) balance the truncation and the number of bisections. [PathSupport](../PolynomialVisits/PathSupport.lean) and [SelectedComplex](../PolynomialVisits/SelectedComplex.lean) give the weighted estimate with no adaptivity requirement. [PathException](../PolynomialVisits/PathException.lean) and [PathComparison](../PolynomialVisits/PathComparison.lean) give `Short.Regular.translation` and `Short.Regular.level_sum` for paths related by `Short.Link`.

### Proposition 8.1

[ShortWindows](../PolynomialVisits/ShortWindows.lean), `Blocks.short_windows`, gives both estimates for arbitrary independent families, weights bounded by one on the sample and any real starting time. The constant for (shortone) is independent of the translation. The signed difference in (shorttwo) uses the **same test** on every date. The time variable is T+i, 0 ≤ i < n. The paper's H and J are T and n here. The first-level target is k 0. [ShortArithmetic](../PolynomialVisits/ShortArithmetic.lean) gives the finite-sample statement `ShortEstimates`. [InitialWindow](../PolynomialVisits/InitialWindow.lean) handles all bounded times.

[GaussianTube](../PolynomialVisits/GaussianTube.lean) proves the uniform return probability by summing the local limit estimate over a central interval. [RegularModel](../PolynomialVisits/RegularModel.lean) proves all the model hypotheses. [CommonLag](../PolynomialVisits/CommonLag.lean) verifies the hypotheses on the random shift using the same-shift and local tail estimates. [ScalarSample](../PolynomialVisits/ScalarSample.lean) returns to the actual count of prime factors. [RateComparison](../PolynomialVisits/RateComparison.lean) proves the published rate as a consequence.

### Alternating levels and the two harmonic tests (§11)

[AlternatingAtoms](../PolynomialVisits/AlternatingAtoms.lean) and [AlternatingBound](../PolynomialVisits/AlternatingBound.lean) prove (alternating) for every prefix, with d the number of irreducible factors. [AveragedSigns](../PolynomialVisits/AveragedSigns.lean) proves (equiv), (equivsq) and the limiting equivalence in `Signs.averages` and `Signs.excess_iff`. For a complex weight the formulas use the real parts of the three averages. Choosing weight one or `Signs.squareWeight` gives the two real cases in the article.

### Independent and translated tests for equal counts and signs (§11)

[SameValues](../PolynomialVisits/SameValues.lean) reduces the joint event to one projection at level zero. [IndependentSigns](../PolynomialVisits/IndependentSigns.lean), `Signs.independent_collision`, proves (collision) with a genuine product of two uniform integers in the dyadic interval. [SameInteger](../PolynomialVisits/SameInteger.lean), `Signs.shifted_collision`, proves the variant for two relatively prime fixed translates evaluated at a single integer. The mean is then a joint mean.

### Parity and prediction (§11)

[NearParity](../PolynomialVisits/NearParity.lean) gives an explicit bound in the central frequency window (`Signs.Carries.parity_profile`). [Guessing](../PolynomialVisits/Guessing.lean) proves `Signs.prediction` for the actual dyadic sample. It uses the supremum over **all** Boolean functions of the count. The two orientations of the parity predictor attain correlations of opposite signs (`Signs.Carries.simple`).

### Sieve with a long auxiliary period (§11, removal of small divisors)

[LongSieve](../PolynomialVisits/LongSieve.lean) and [LongDiscrepancy](../PolynomialVisits/LongDiscrepancy.lean) prove `Valuations.Scale.long_test`. The auxiliary period is allowed up to the sample size times `exp(-9 σ L / 10)`. [BalancePrime](../PolynomialVisits/BalancePrime.lean) and [BalanceProduct](../PolynomialVisits/BalanceProduct.lean) bound the signed model expectation (`Valuations.RootLimit.balance_bound`).

### Summing the arithmetic errors in (removed)

[RoughSetting](../PolynomialVisits/RoughSetting.lean) and [RoughDivisor](../PolynomialVisits/RoughDivisor.lean) give the relative bound on each divisibility class. [RoughFees](../PolynomialVisits/RoughFees.lean) bounds the finite Euler product. [InitialSum](../PolynomialVisits/InitialSum.lean) and [RemoveSmall](../PolynomialVisits/RemoveSmall.lean) prove `Signs.initial_bound` and `Signs.removed`, including weight one and the small-prime square restriction. `initialSum` filters to rough divisors internally.

### Full squarefree weight in (removed)

[RoughPowers](../PolynomialVisits/RoughPowers.lean) and [PartsBound](../PolynomialVisits/PartsBound.lean) bound the sum of absolute coefficients on one input. [SquareGrowth](../PolynomialVisits/SquareGrowth.lean) and [SquareTail](../PolynomialVisits/SquareTail.lean) prove `Signs.removed_square` using `Signs.square_gap`. This covers the full squarefree indicator of n²+1.

### The conditional large-divisor criterion (unknown)

[DivisorCoefficients](../PolynomialVisits/DivisorCoefficients.lean) gives the coefficients as actual polynomial coefficients and proves the finite telescoping identity and the bound `2^Ω`. [LargeRemainder](../PolynomialVisits/LargeRemainder.lean) identifies the signed level exactly and bounds the complementary divisor by `5 X^(1+η)`. [SparseLevels](../PolynomialVisits/SparseLevels.lean) and [DivisorTest](../PolynomialVisits/DivisorTest.lean) give `Signs.chowla_divisors`, `Signs.chowla_divisors_on` and the general `Signs.divisor_test`. The large-divisor cancellation remains an explicit open hypothesis.

### The final threshold (§§5 and 11)

[LastThreshold](../PolynomialVisits/LastThreshold.lean) proves `LastBit.final_threshold` on an explicit array of independent Poisson(1) increments. [LastCount](../PolynomialVisits/LastCount.lean), [LastMoments](../PolynomialVisits/LastMoments.lean) and [LastEntropy](../PolynomialVisits/LastEntropy.lean) verify the hypotheses of the entropy argument for the shifted process. [EvenEntropy](../PolynomialVisits/EvenEntropy.lean) proves the lower bound.

### The two introductory examples and the general positive test

[OpeningQuadratics](../PolynomialVisits/OpeningQuadratics.lean) gives (intro1) and (intro2) on the same integer, including a Bézout identity for the neighboring polynomials. [FrequencyExceptions](../PolynomialVisits/FrequencyExceptions.lean) proves the exceptional-weight bounds, counts the indices in (band), and gives the off-center estimate for the parity window. [PositiveSubseries](../PolynomialVisits/PositiveSubseries.lean) proves the general positive test and the exceptional-weight estimate in §11.

Theorems 1.1–1.3, Corollary 1.4, Lemma 2.1, Proposition 3.1, Lemma 5.1, both lemmas in §6, Proposition 7.1 and Theorems 7.2, 10.1 and 11.1 are proved. The mixed projection, variation and Stein results apply to any fixed positive number of independent samples. This includes (weightedtv), (weightl2), (unwl2), (transfer) and (visittransfer). The estimates (localfacts), (exceptionalp), (actualmom), (actualtail), (pcmax), (pclip), (pctail), (pcllt), (rowvis) and the model Bessel estimate are proved. The simultaneous coupling, (sameshift), (dtail) and (tiltlocal) hold for arbitrary independent families, with (defect), (Eun) and (Dmoment) for each family. Equations (steinsign), (strongfreq) and (band) are also proved. Both halves of (visitmoment) are proved at every order, as are the bound for repeated times and both simplex asymptotics. All central moments converge in the model and on the arithmetic sample with any uniformly bounded perturbation of the target. The arithmetic central distribution limits in Theorem 1.3 are proved. For moving targets, the arithmetic moments of any sum of tested masses converge to the record integrals. A single moving target has the gamma limit, with all moments. Distinct leading displacements give the joint product of the gamma laws. The full Laplace formula holds for all the tested masses. The random measures converge jointly in law in the weak topology. Their tested masses converge in all joint moments, also at step functions. The groups with different leading displacements are independent in the limit, as are restrictions to disjoint time intervals. In (tiltlocal) a one-sided range suffices on the arithmetic side. Proposition 4.2 is proved, including the Gaussian bound at all levels. Theorem 4.1 is proved, including the replacement of the exact transform by its leading term. Proposition 8.1 is proved for polynomial values with an improved logarithmic factor. All sixteen numbered results are proved. The applications in §11 are proved with the stated open hypotheses preserved.
