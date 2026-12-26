# Proof map for visits

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25615310).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | The distribution as the prime cutoff varies | `th:entropy`, `th:local`, `th:visits`, `cor:one` | Theorem 1.1 reduced to §§3 and 5. All four arithmetic results remain open |
| 2 | A relative sieve estimate | `lem:relative` | Open |
| 3 | One coupling for all thresholds | `prop:couple` | Open |
| 4 | Short windows and moderate deviations | `th:windows`, `prop:mgf` | Open |
| 5 | Independent increments above the cutoff | `lem:poisson` | Open |
| 6 | A quadratic estimate for Charlier expansions | `lem:chaos`, `lem:diff` | Both proved |
| 7 | The mean correction and relative entropy | `prop:remainder`, `th:stein` | Proposition 7.1 proved. Stein bound open |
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

- [SignedLaw](../PolynomialVisits/SignedLaw.lean) treats complex weights and total variation. [ShiftCell](../PolynomialVisits/ShiftCell.lean), [ShiftBound](../PolynomialVisits/ShiftBound.lean), [Minkowski](../PolynomialVisits/Minkowski.lean) and [ShiftSum](../PolynomialVisits/ShiftSum.lean) construct the central part and sum its weighted squared norm.
- [EuclideanShift](../PolynomialVisits/EuclideanShift.lean) converts (shiftlaw) to the moment in [ShiftMoment](../PolynomialVisits/ShiftMoment.lean). [ShiftTails](../PolynomialVisits/ShiftTails.lean), [ShiftPartition](../PolynomialVisits/ShiftPartition.lean) and [Shell](../PolynomialVisits/Shell.lean) handle the complementary variation. [PoissonExponential](../PolynomialVisits/PoissonExponential.lean) proves the exponential tail bound from the Poisson marginals.
- [Remainder](../PolynomialVisits/Remainder.lean), `Counts.decomposition`, proves both bounds in Proposition 7.1 for any common test of modulus at most one. The input is a coupling satisfying the stated mismatch, rate and shift bounds. Its arithmetic construction remains open.

- [GridMean](../PolynomialVisits/GridMean.lean) and [PoissonLinear](../PolynomialVisits/PoissonLinear.lean) give the moment formulas. [PoissonQuadratic](../PolynomialVisits/PoissonQuadratic.lean) proves (exactchisq). [PoissonReverse](../PolynomialVisits/PoissonReverse.lean) gives the second exact identity with the corrected denominator.
- [PoissonComparison](../PolynomialVisits/PoissonComparison.lean), [CountLattice](../PolynomialVisits/CountLattice.lean) and [TransferredCost](../PolynomialVisits/TransferredCost.lean) pass from the integer lattice to the corrected law on the nonnegative lattice.
- [Entropy](../PolynomialVisits/Entropy.lean) bounds total variation. [PoissonProjection](../PolynomialVisits/PoissonProjection.lean) proves (projectionkl) and the minimum property. [EntropySplit](../PolynomialVisits/EntropySplit.lean), [ShiftEntropy](../PolynomialVisits/ShiftEntropy.lean) and [CoupledEntropy](../PolynomialVisits/CoupledEntropy.lean) deduce a finite sum estimate from (logtail).
- [LogCell](../PolynomialVisits/LogCell.lean), [LogDensity](../PolynomialVisits/LogDensity.lean) and [Fourth](../PolynomialVisits/Fourth.lean) prove (logtail) from the moment and atom estimates. [LargeTimes](../PolynomialVisits/LargeTimes.lean) also treats bounded times.
- [EntropyTheorem](../PolynomialVisits/EntropyTheorem.lean), `Counts.entropy_theorem`, proves the three conclusions of Theorem 1.1 for any process with the stated probabilistic inputs. The fourth moment, maximum atom, mean approximation and common coupling for the actual prime counts are still required.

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

Lemma 2.1, the two estimates in (localfacts), the conditioning assertions at the end of §2, the arithmetic rates in §5, the two lemmas in §6 and Proposition 7.1 are proved, as are the four projected Poisson bounds (pcmax), (pclip), (pctail) and (pcllt). The row bound (rowvis) and the model Bessel estimate are proved for arbitrary positive dimensions. Theorems 1.1 and 7.2, both upper bounds in Theorem 1.2, (weightl2), (unwl2), (transfer), (visittransfer) and (weightedtv) are reduced to explicit probabilistic inputs. The arithmetic coupling, the arithmetic local estimates, optimality and limit laws remain open.
