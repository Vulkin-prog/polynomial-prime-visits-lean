# Changes from version 1

## §6 · Two changes of proof for Lemma 6.1

1. The Poisson mass recurrence shifts the first count in a product law. Transferring a forward difference to the later observation lowers its polynomial degree. Induction gives joint orthogonality and integrability together. This avoids extracting coefficients of an expected infinite series. The generating function is proved separately for every complex argument.
2. Suppose the means are nondecreasing and positive on the window, with slopes at least one and additive error bounded by $E$. Fix any integer $h \ge 1+3E$. Over one such step the means increase by a factor at least $1+1/i$. For a given multi-index let $K$ denote its correlation kernel. Bernoulli's inequality yields
   $$K(i,i+h)^2(1+|\alpha|_1/i) \le 1,\qquad w_i \le 4(1-K(i,i+h)).$$
   For $j \le i$, multiplication by $K(j,i)$ gives the difference of two entries in row $j$. Sum with stride $h$ on the right, and use $w_{i+h} \le w_i$ on the left. At most $h$ entries remain on each side. The resulting bound is $8h$, without separating near and distant times. It applies as soon as the fixed growth condition holds, in any finite dimension.

## §6 · Self-duality, completeness and Lemma 6.2

The Charlier recurrence gives $q(x) C_\alpha(x)^2=q(\alpha) C_x(\alpha)^2$. Sum over $\alpha$ and use the polynomial norm at index $x$. This gives the diagonal Parseval identity for each indicator and hence its expansion against any test variable. It also gives completeness on the full product law. No complex change of variable is required for this step.

On the band $\tau_a/2\le x_a\le 2\tau_a$, the two adjacent masses differ by a factor at most two. We prove a finite expansion bound first, then take limits in finitely many cells. The allowed cells need only be injectively indexed, with both endpoints in the band and a common displacement. Their intermediate counts stay in the band. There is no need for a particular path to be fixed in advance.

For the paper's boxes take $4\delta j\le \tau_{aj}$ and $B=1/(4\delta)$. The right side in (centdiff) can be taken to be
$$8^{\|w\|_1}(8B+24)\,8h\,\mathbb E|F|^2.$$
The constant coefficient is removed explicitly. Its uncentered contribution already diverges for one coordinate with mean $j$.

## §7 · Proof details

The local split for the entropy density allows any threshold factor greater than one. The choice 2 recovers the constants in the text, including zero probability masses.

## §7 · Translated Poisson masses

The linear correction at an observation cell is a single weighted Charlier polynomial of degree one in each chosen direction. Apply the finite form of Lemma 6.2 to this polynomial and remove the last lattice step. The denominator stays at the starting cell, including for a reversed step. This avoids counting all pairs of steps. For $B=1/(4\delta)$ the squared bound in (secondorder) is at most
$$3\cdot 8^{\|w\|_1}(8B+24) B/j^2.$$
It holds with no assumption linking the means at distinct times. The estimate before passing to the box applies to any injective family of initial cells with a common displacement and both endpoints in the central band.

## §7 · Common shift and weighted remainder

Proposition 7.1 only uses one exponential moment of the shift, $\mathbb E 32^{\|U\|_1}\le C$. Its constant need not be small. For the Euclidean tail given in the paper we can replace the decay parameter $c$ by $c/(r+1)^2$ to obtain the corresponding estimate with $\ell^1$ length in dimension $r$. Summing a geometric majorant gives this moment. Cauchy–Schwarz then bounds the sum over shifts with the cost from §6.

The remainder estimate also applies to an arbitrary measurable integer vector $Z_j$ satisfying the mismatch budget. We first charge the full difference between $Z_j$ and $N_j+U$ to the error at cost at most twice the mismatch probability. Outside the box it now suffices to control the centered Poisson tails and the shift. A single tilted exponential gives the count bound. For a long shift the fourth-power tail bound already suffices after taking the square root and summing over time. In particular no separate tail hypothesis for $Z_j$ enters this proposition. It is still needed in other parts of the paper.

## §7 · Changing the denominator in the quadratic remainder

Let $q_t$ be a product Poisson law with strictly positive means. Write $u=t+w$ and $S(x)=\sum_i w_i(x_i/t_i-1)$. For $R=q_u-q_t(1+S)$, the paper gives the exact value
$$\sum_x R(x)^2/q_t(x)=e^a-1-a,\qquad a=\sum_i w_i^2/t_i.$$
Lean checks the identity for any nonnegative $u$, even if some new means vanish.

If all new means are positive, a second identity gives the error directly in the norm needed in the entropy proof. Write $b=\sum_i w_i^2/u_i$. Then
$$\sum_x R(x)^2/q_u(x)=e^b(1-b+b^2)-1\le e^b b^2.$$
Indeed $q_t^2/q_u=e^b q_v$ pointwise, with $v_i=t_i^2/u_i$. Under $q_v$ the score $S$ has mean $-b$ and variance $b$. Expanding the square proves the identity. The inequality follows from $1-b\le e^{-b}$. Thus one can transfer the linear correction over the entire lattice at once. Only the original central error from Proposition 7.1 needs a comparison of the two weights on the box. No priority claim is intended.

The information projection allows zero coordinates in the actual mean. Such a coordinate vanishes on every cell of positive mass. The proof of the total variation bound uses the elementary square-root inequality for the entropy density and gives $\mathrm{TV}^2\le\mathrm{KL}$, which suffices for summability. The proof of the logarithmic moment uses the monotone upper approximation in Stirling's formula and the assumed fourth moment and maximum atom.

The reduction handles the initial indices separately by comparison with all means equal to one. The final explicit bound is uniform over the chosen finite set of times and independent of its last index. It does not construct the coupling or supply the arithmetic moment and atom estimates.

## Projected remainder in §7

Cauchy–Schwarz on the fibers gives the bound even for a nonadditive projection that changes at each time, provided bounds for the projected reference measure and the entire residual are known. Instead of separating the cells where one summand dominates, the proof uses |a+b|² ≤ |a|² + 2|a+b||b|. In particular there is no need to estimate the local concentration of the exceptional measure. For the residual of the paper, additivity of the projection handles translations by the columns. The scale may be an arbitrary nonnegative function in place of the particular power of time.

## §7 · Stein differences

The proof of Theorem 7.2 admits three simplifications once the probabilistic inputs are available.

1. For a complex measure $f$, put $E(x)=|f(x)|^2/q(x)$ and $c(x)=x_i/\tau_i-1$. The Stein square at $x$ divided by $q(x)$ equals the backward difference square at $x+e_i$ divided by $q(x+e_i)$, plus
   $c(x+e_i)E(x+e_i)-c(x)E(x)-E(x)/\tau_i$.
   Summing on a smaller box leaves an annulus and a nonpositive term. The ordinary difference estimate therefore suffices for both operators.
2. Linearize the comparison law once using (exactchisq). Two differences of $q$ give exactly the translated remainder for $e_i+e_l$, including the case $i=l$. This handles bounded perturbations of the reference means without integration along a parameter segment.
3. For the tails use the sum of the actual and comparison laws as the positive majorant. Fiberwise Cauchy–Schwarz and the maximum atom bound give the required weighted sum from fourth moments alone. The extra coordinate multiplier is absorbed outside the box by a constant times the squared displacement divided by $j^2$.

The proof works for arbitrary comparison rates within bounded distance of the model, with the specified linear lower bound and projected maximum. The initial segment uses only bounded ratios of the actual first moments to the comparison rates. The estimates remain conditional on the arithmetic inputs.

## Projected Poisson atoms and transfer

For (pcmax), lift a cube of side ⌊√j⌋ + 1 in the target lattice. Distinct translates of each finite subset of a fiber are disjoint. A product of one-dimensional majorants covers all the translated masses, and its total mass is bounded by the first variation of each Poisson law. This gives the full power of j without a Fourier transform. A signed exponential tilt gives (pctail) and the extra factor 1/√j in the one-step difference. A lift of each coordinate then gives (pclip). The same constant works for zero parameters at bounded times.

The estimate (unwl2) can be combined with a simultaneous squared ℓ¹ estimate. The proof uses the scalar divergence inequality and fiberwise Cauchy–Schwarz. The proof of (transfer) keeps the sum of the reciprocal scales outside the well-coupled times explicit. Taking the conjugate phase at the very end gives (visittransfer) for every deterministic selection of levels and coefficients. These transfers use the common coupling and the atom bounds established later.

## Retaining the entire weighted vector

For (weightedtv), one can remove the assumption on the maximum actual atom. Take the scale of the quadratic term to be zero in the full remainder estimate and retain the squared ℓ¹ term. A direct second-moment calculation for the likelihood ratio controls the replacement of the Poisson law even when the new mean has a zero coordinate. The proof allows any sequence of means at bounded distance from the model. The same bound holds after a different deterministic map at each time.

## Separating the weight from the Poisson process

For (rowvis), pairwise times suffice. The increment law follows by cancellation of the nonvanishing Poisson characteristic function. This avoids any additional assumption on its distribution. The rate monotonicity follows from the mass at zero. In the long-lag argument the first absolute moment follows from the second moment and the bounded displacement of the mean. Integration against the earlier law replaces an independent copy. The row estimates use a discrete primitive for both tails, with total cost at most four, and two injections for the comparable times. The result holds in any finite dimension for an arbitrary subset of times with linear rates, with the original normalization. The weight may be any square-integrable test on the common space.

## Uniform Gaussian approximation and local upper bounds

The proof of (pcllt) uses an explicit coercivity estimate on the whole frequency cube. Lift each standard basis vector of the output lattice to an integer combination of the columns. The triangle inequality for chords on the circle, followed by the lower chord bound on $[-\pi,\pi]$, controls the squared norm of the torus variable by a constant times the sum of the column losses $1-\cos\theta_i$. This gives one integrable bound for the scaled Fourier error. An additive perturbation of at most $D$ per rate costs at most an exponential factor depending on $D$ and the input dimension. The same proof covers zero rates at bounded times. The matrix in the limiting density is the unperturbed covariance, with the exact determinant and drift from §1.

Both local upper estimates now follow in every positive dimension under the same coupling, rate and maximum assumptions. For the unweighted estimate use the transfer bound with the constant test one. The two suprema over integer levels can be taken separately at each time by approximating the supremum of a finite sum. Optimality is a separate assertion.

## §2 · Root estimates and the arithmetic rates

**Prime powers.** A direct separation argument avoids lifting to the $p$-adics. Fix $D>0$ with $P U+P' V=D$ over $\mathbb Z$. Suppose $0\le x,y<p^k$ are two roots after translation by $s$ and $y-x=Dp w$. Taylor expansion and the certificate give
$$p^k \mid D(y-x)(1+p c)$$
for some integer $c$. The factor $1+p c$ is a unit modulo $p^k$. Each root is therefore determined by $x+s\bmod p$ together with the two integers
$$\lfloor x/p\rfloor\bmod D,\qquad \lfloor D x/p^k\rfloor.$$
Indeed the first two data imply $Dp\mid y-x$ and the third then gives $Dx=Dy$. The bound for each translated polynomial is at most $D^2\rho(p)$ and applies to the bad primes as well. A union bound gives the first half of (localfacts) for an arbitrary finite family.

**The reciprocal sum.** There is a proof avoiding the prime ideal theorem. The needed input is linear upper and lower bounds for the number of integral ideals of bounded norm, supplied by the ideal counting asymptotic in Mathlib. Partial summation gives harmonic mass comparable to $\log y$. Removing all multiples of each prime ideal over $p\le y$ successively leaves only the unit ideal below norm $y$. Each removal costs at most a fraction $1/N\mathfrak p$ of the remaining mass. This bounds the prime sum from below.

For the other direction, form the squarefree products of these prime ideals with weights $1/N\mathfrak a$. Their weighted mean log norm is bounded by the sum of $\log N\mathfrak p/N\mathfrak p$, which is at most $2[K:\mathbb Q]\log y$ by the ramification identity and the elementary factorial bound on the rational primes. Hence at least half the mass has norm at most $(\lfloor y\rfloor+1)^{4[K:\mathbb Q]+1}$. The harmonic upper bound at this endpoint suffices. Both logarithmic approximations cost a bounded sum of squared reciprocals. The primes of inertia degree greater than one contribute a bounded amount as well.

Kummer–Dedekind identifies the degree-one terms for a primitive integral generator outside its conductor exponent. The nonzero discriminant of the power basis supplies a nonzero integer in that conductor. Integral normalization treats leading coefficients that are not units. Separability and nonzero resultants allow addition over the rational factors. This proves the second half of (localfacts) for every polynomial in the paper. These are alternative proofs for the formalization. No priority claim is intended.

The sum of $\rho(p)/p$ over the precise half-open prime band gives the Poisson rate. Its deviation from $b_i t$ is bounded independently of $X$ and $t$. The stride estimate in the Charlier argument now follows for these rates, including translated grids. The simultaneous matching argument below constructs the required coupling.

## §2 · Relative sieve

A variant of the block argument proves a relative estimate for arbitrary nonnegative periodic base weights and fractional local tests between zero and one. For each block write $U$ for the even Bonferroni truncation and $E$ for the first omitted unsigned term. If $P$ denotes the exact avoidance factor, then
$$2\prod U-\prod(U+E)\le\prod P\le\prod U.$$
This follows by multiplication from $0\le P\le U$ and $2U\le P+(U+E)$. There are just two products to expand. All coefficients have absolute value at most one.

If $f$ is a nonnegative function of period $q$, its sum over an interval of length $N$ differs from $N$ times its mean by at most $q$ times its mean. Deleting any $D$ points and adjusting the sample size costs at most another $Dq$ times that same mean. Hence the Chinese remainder theorem gives **relative** errors already on individual intersections, even when the base condition is rare. The cost of the absolute coefficients divided by the product density is at most $\exp(3\sum g(p))$. No bound on the number of expanded terms or lower bound for a single residue class is needed.

For the first omitted term of order $r$ use the generating product evaluated at $2+u$, giving the upper bound $\exp((2+u)\sum g(p))/(2+u)^r$ within each block. The factorial estimate is unnecessary. The elementary inequality $\sum_{p\le x}\log(p)/p\le 2\log x$ suffices for both block and total estimates. The resulting explicit relative bound is $11\exp(-cu\log(2+u))$ in `Relative.Regime.interval`. The endpoints and base-period budget are specified in `SieveThreshold`.

## §2 · Valuation configurations and the omitted mass

**Lemma 2.1.** The proof allows arbitrary finite subsets of the indicated primes, arbitrary integral translations and zero-density cells. The deletion cost depends on the total degree. One can impose any nonnegative extra periodic weight of period at most $X^{\sigma/4}$ coprime to the selected primes. The divisibility condition in the paper is obtained by taking the period to be the requested divisor itself.

For the product tail take $\gamma=u\log(2+u)/(8L)$. At a single prime the ratio $p^\gamma/p$ is at most $3/4$. Summation by parts on the maximum valuation gives the factor $\exp(4C(p^\gamma-1)/p)$, even for an arbitrary finite selection of valuation vectors. Finite projections bound every partial sum on the list space. This avoids an infinite Euler product and any assumption on its convergence. With $c=\sigma/2000$ and the threshold in `Relative.sieveThreshold` the model and empirical tails at $X^{\sigma/100}$ have constants 1 and 12 multiplying $e^{-cu\log(2+u)}$.

## §2 · Conditioning

**Explicit uniformity.** The existence and relative estimates continue to hold after prescribing any admissible list. The argument keeps the probability of the conditioning event as a common factor until the last division. With $c=\sigma/2000$ this gives $11\exp(-\frac c2\min(M e^M,L))$ for the relative error of the prescription. For a disjoint list in the smaller band with product at most $X^\kappa$ it gives $44e^{-cu\log(2+u)}$ after conditioning. The entire conditional tail over larger lists costs at most $45e^{-cu\log(2+u)}$. The auxiliary divisor bound has the explicit factor $3C^{\omega(l)}/l$. The arithmetic cutoff proof uses $M\ge32$ and $2M^2$ above the fixed sieve threshold.

## §3 · A common coupling

**More thresholds at no probabilistic cost.** For one family the matching works for every initial segment of the list of primes. On a given block take the product of the remaining point masses divided by the larger of the two remaining block masses. At least one side is exhausted in that block, including the case when its mass is zero. This property persists through all subsequent allocations. It proves maximality at all the nested partitions simultaneously, including partitions with infinitely many cells. There is no need to choose dyadic scales in the construction.

Consequently the exceptional probability in (Eun) is at most $45e^{-cu\log(2+u)}$ for any allowed initial segment. A single event in (sameshift) works simultaneously for every threshold $r\in[t,M]$ and every additive score on prime valuation vectors in a fixed abelian group. The result uses the scale $u=t^2$ itself. Neither the bound on total discrepancy nor a tilted level bound follows from this identity alone.

## §3 · A uniform exponential moment for the full discrepancy

**Extension of (dtail) and (Dmoment), one family.** The paper proves super-exponential decay up to $M^2$ and derives all fixed power moments. The same coupling also satisfies $\Pr(D\ge h)\le K\exp(-\eta h)$ at every height $h\ge0$, with fixed $\eta>0$. Thus $\mathbb E\exp(\eta D/2)$ is bounded without truncating the discrepancy. The rate $\eta$ can be small. In particular this extension alone does not give the arbitrarily large exponential parameters needed for the shift in §5.

Here are the additional steps.

1. For the primes above $y_u$, sum the maximum multiplicity at each prime. The exponential parameter $\log(2+u)/4$ keeps the geometric ratio at most $3/4$ throughout the sieve range, since $u\log(2+u)\le2L$. An elementary dyadic bound on reciprocal primes controls the product moment. If these maxima sum to at most $u$ and there is agreement below $y_u$, then $D<(1+r(B+1))u$.
2. Take $u$ to be the smaller of $h/(1+r(B+1))$ and $\min(e^M,L/\log L)$. The latter parameter satisfies $6u\log(2+u)\ge e^M$ when it is selected. This follows from $z_M\ge3/2$. Consequently the error is exponentially small in $h$ up to any fixed multiple of $e^M$, after adjusting constants for bounded $u$.
3. For still larger heights use the deterministic bound $rB e^M$ on the actual volume and the model exponential moment at parameter $1/4$ on the sum of maximal multiplicities. Its logarithm is at most $4C(8B+12)e^M$. The threshold and the two regimes are explicit in `distanceLimit`, `distanceRate` and `distanceFactor`.

No independence of the agreement event and the remaining primes is used. The discrepancy bound applies to each separable polynomial family under the stated size bound, including mixed choices of multiplicity and distinct-prime counts.

## §5 · One coupling for both counting conventions

**Prime-by-prime comparison.** Couple the full valuation vector to the independent Poisson coordinates before choosing whether to count multiplicities. Declare failure if the two vectors differ or if the maximum valuation exceeds one. On the complement both conventions work at once, independently in every coordinate.

Write $r$ for the number of coordinates and $C$ for the single-prime upper bound in §2. When no two polynomials have a common root modulo $p$, the failure probability is at most $((rC)^2+rC)/p^2$. The proof subtracts the probability of a square divisor directly from each first-root probability. This removes the simple-root assumption from this comparison. At other primes the same numerator divided by $p$ suffices. The common marginal is used to extend the arithmetic coupling even in the presence of zero-probability cells.

## §§3, 5 and 8 · One arithmetic sample on a translated grid

**Uniform exceptional primes.** The product of nonzero pairwise resultants supplies one integer divisible by every prime where different polynomials have a common root. Its logarithm is bounded linearly in $L$, by expansion of the Sylvester determinant in the translation parameters. This gives both (exceptionalp) estimates. Any positive integer divisible by all common-root primes can serve as a carrier. Bounds involving its logarithm require the corresponding size estimate. In particular primes where a single polynomial has multiple roots cause no additional error here.

**Admissible times in Theorems 1.1 and 7.2.** In each family, a
[carrier](../PolynomialVisits/BadCarrier.lean) is a positive integer $d$
divisible by every prime at which two distinct shifted polynomials have a
common root. The test in the library and both comparison modules now
quantifies only over primes. An earlier definition tested composite
moduli as well. Removing that restriction lets one count a prime once,
irrespective of its multiplicity in a resultant. At time $t$ with
$z_t<L^2$, each family must admit such a $d$ with $\log d\le A$. At
$z_t\ge L^2$ this extra condition drops out. A bounded nonzero resultant
product still suffices for the entire grid, as in the paper.

The local coupling, the smoothing estimate and the exponential remainder
use separation only at a prime. Each proof supplies primality explicitly.
For two translates $X$ and $X+p^k$ with $p$ prime and $k\ge1$, the test
reduces to $d>0$ and $p\mid d$. The [Lean check](../scripts/PrimeCarrier.lean)
also proves the exact time condition for the shift $4$, where the least
carrier is $2$ even though a common root exists modulo $4$.

**Simultaneous counting conventions.** The estimate (shifterr) bounds the probability that *some* coordinatewise choice of $\omega$ or $\Omega$ fails, with no union factor depending on the number of choices. Each convention uses its own single displacement for the whole grid. Its law satisfies (shiftlaw). The displacement can depend on the Poisson process. Disjoint families of prime bands carry jointly independent vector increments, even for empty bands. The proof sums two geometric series, one from each end of the grid. It allows arbitrary subsets of a translated grid.

**Weighted variation.** The final statement uses sums of complex weights on the actual finite sample. Combining the common coupling with the Charlier bound gives (weightedtv), with no estimate of the largest arithmetic atom. Times with $z_{j+\alpha}< L^2$ cost at most 11 in the sum of $1/\sqrt{j}$, uniformly in the translate. The proof uses $M\le j+10\sqrt j$ there. A bounded initial segment is accounted for separately. The current arithmetic applications cover one sampled integer. The block construction below gives the product of several independent families.

## §3 · Means, tails and moments without a coprimality assumption

**Additional scope.** The coordinate means, the centered fourth moment and the deviation bound in (actualtail) hold for the conditioned finite sample even when different polynomials have a common factor. The uniform upper bound for the polynomial values is still assumed. These estimates concern deviations of the whole vector. They do not imply the separate local bound for a single atom.

**Alternative route.** For a single coordinate the event of a first hit can be integrated at modulus $p$. Prime powers of order at least two then cost at most $16 C |\theta|/p^2$ in the logarithmic upper bound, for $|\theta|\le 1/4$. The local argument is valid also at the exceptional primes. It uses no expansion of a complex logarithm. Applying both signs near zero, and using the first discrepancy moment, bounds the mean error. The exponential moment of the discrepancy transfers the centered exponential estimates from the model directly to the integers.

**Stronger deviation statement.** For every $y\ge 0$, the probability of a centered Euclidean deviation of at least $y$ is bounded by $K\exp(-c\min(y^2/t,y))$. All positive moments of the centered Euclidean length divided by $\sqrt t$ are uniformly bounded. This does not supply the extra local factor $t^{-d/2}$ in (gausstail).

## Local probabilities and entropy

The new proof uses only a pair of distinguishable outcomes for each lattice direction at a prime. Extracting those two masses in the triangle inequality gives Fourier damping for arbitrary finite truncations of the product. It requires no moments for the other outcomes. Summing over the coordinates gives a lower bound proportional to time after removing the primes dividing the resultant and both ends of the prime range. The same proof applies to products reweighted at every prime by an allowed power of the maximum valuation.

For the tail above the sieve cutoff, use this last result on the full product with a change of weight only above the cutoff. This obtains the tail and the local factor together. For the disagreement, first restrict the one-sided defect to the required partial levels and use the local Rankin bound there. The small displacement costs at most a box of integer shifts before projection. No independence of disagreement and large-prime valuations is used. Retaining the polynomial factors until the last summation makes the constants explicit.

The result gives (tiltlocal) at zero at every level for both variables, and (actualtail) and Theorem 1.1 for one integer with any number of coordinates. A bounded integer carrying all common-root primes suffices in place of a bounded resultant for the full entropy grid. A fixed bound on its logarithm enters the implied constant. The proof covers translated grids and arbitrary subsets. For nonzero tilts and short windows see the saddle estimates below.

## Local, projected and Stein estimates on the actual finite sample

Both upper bounds in Theorem 1.2 are obtained from the weighted transfer to the independent Poisson increments and Gaussian approximation, in any positive dimension. The same proof estimates a translated sample at times j + α, 0 ≤ α ≤ 1, against the profiles and weights at integer j. Both suprema are taken separately at each time. The weight may depend arbitrarily on the integer and is constant across the times. The passage through relative entropy is unnecessary for this local argument.

The proof of Theorem 7.2 uses a fourth moment about the Poisson rates, deduced from the arithmetic fourth moment about the empirical means and their bounded displacement. For initial times it compares the means by a bounded ratio. As in the previous entropy argument, a bounded carrier of the primes with common roots suffices to include the full grid. The empirical-mean estimate (unwl2) has an extra summand, the squared variation norm. The coupling bounds (weightl2), (transfer) and (visittransfer) hold on the same enlarged probability space, even with tests that see the other variables of the coupling.

## Independent samples and mixed coordinates

The product coupling carries the uniform measure on the actual finite set of tuples. Tests can therefore depend on all the integers. To bound atoms of a projection, expose the blocks successively. On the image of the next block take integral coordinates in a basis of its image lattice. On the remaining variables project to the quotient by the rational span of that image. The dimensions over the rationals add to the target dimension. For each block the integral rank is at least the rational dimension used in this argument. Resampling the exposed block leaves the other coordinates fixed and bounds the conditional probability of hitting any required value. Ignoring torsion on the quotient side can only enlarge this upper bound. Iteration fixes one surjective map for each block independently of the size and level parameters. The costs multiply and the powers of the square root add with no logarithmic loss.

This argument proves the peak bound even if no block maps onto the entire target. It also permits an extra event in each block. For the unweighted and weighted comparisons we take the intersection of the regular time ranges and pay once for its complement. The arithmetic comparison is made directly with the Gaussian of the full covariance matrix.

## Entropy and Stein estimates for several integer samples

The true reference means can differ between blocks, including at the same time. The proof on the product lattice first reindexes a vector by its blocks. A nonnegative sum on cofinal boxes proves the product mass and the first moment for each coordinate. A fourth central moment for each block suffices, by the square of a finite sum. No approximation to the true means is used in the definition of relative entropy. The arithmetic law is also identified with the frequency on the finite set of tuples.

The two Stein estimates use the target given by factor multiplicity times the integer grid index. The test can have modulus at most one on the sample and need not factor over blocks. In the total variation bound the short end is included by the inverse time budget. In the entropy theorem we impose the regular-time condition from the paper separately on each family.

## Independent increments on all the blocks

The product construction retains the actual coupling in each family. For arbitrary disjoint real intervals we compare point masses on the lattice of increments, exchanging two finite products. This gives independence of the full vectors on all the intervals, including collections of more than two intervals.

The shift on the whole lattice is controlled by projecting to a block of maximum radius and reducing the exponent by a fixed dimension factor. The exceptional set is a union over all blocks and counting choices. Its complement gives the equality on the original integer tuple. The same set works for all the conventions, so in particular they can be compared on the same probability space.

## Small prime factors and both signs

Theorem 11.1 works for any complex weight of modulus at most one on the sample. The identity on every sign class uses this weight and its product with the full Liouville function. Both are fixed throughout the time range. The sum of the two variation errors controls all bounded tests of the large-prime count, hence all real frequencies with the same bound. The dyadic endpoints are real and the sample is exactly the integers in the half-open interval. A polynomial growth bound chooses the upper exponent and the endpoint cutoff is exactly 3/2. For the square of the Möbius weight, Lean identifies the product with the Möbius function itself. Both arithmetic functions use their Mathlib definitions.

In dimension one a telescoping inequality gives `1/j ≤ 2 visitWeight 1 j` without a limiting comparison of the weights.

## The positive-count criterion

The positive-count assumption in Corollary 1.4 is explicit. Both iterated upper limits are taken in the extended reals, including on an arbitrary set of indices. The formal proof does not interchange the two limits. It first chooses finitely many indices of a given parity with sufficiently large reciprocal sum, then uses a common threshold for the real endpoint. The two parities bound the two sides of the actual bias. The final dyadic summation is an induction on the integer endpoint using the interval with left endpoint exactly half that integer, followed by a floor comparison.

This proves the conditional implication. The stated upper limit for the positive counts remains an open hypothesis.

## Frequencies separated from parity

For the sign-weighted count, the forward Stein difference acquires a plus sign. For the other first difference the boundary term at zero is included by extending the density by zero. Its discrete Fourier transform yields the multiplier `1 + exp(iθ)` in absolute value. A nearest odd multiple of π gives the lower bound η/π for this multiplier outside the excluded arcs. The exponential comparison term is summed by a telescoping inequality. The constant in (band) is uniform for all positive η with the supremum of nonnegative quantities defined to be zero on an empty band.

## Repeated visits in §9

Let L be the weighted count with weights in [0,R]. Removing the diagonals from its q-th power costs at most q(q−1) R L^(q−1)/2 for q ≥ 1, pointwise. Marking one time and distinguishing whether it is already present in the set of distinct times proves the bound without any independence assumption. The uniform upper bound for moments also applies to signed weights by taking absolute values. In it the peak bound K enters through the explicit constant (2qR)^q + 2^q q! (RK)^q.

## A change of variables for the singular Riemann sums

For d = 1 use g = floor(T x²) + 1 on the whole real line. The factor that corrects the volume of each cell to 1/√(Tg) is (1 + √(1 − 1/g))/2. The limiting domain of the sum constraint is exactly the open Euclidean unit ball in the new coordinates. This gives π^(q/2)/Γ(1+q/2) directly, including the treatment of small gaps.

For d = 2 use g = floor((T+1)^u) with correction 1/(g log(1+1/g)). The limiting domain has volume one and the natural finite normalization is log(T+1). Both corrections are bounded by two and tend to one. The argument works with moving integrands and signed weights under a common bound.

## A three-moment proof of positive excess

For x ≥ 0, A ≥ 0 and D > 0, the positive part of x − A is at least (x² − Ax − x³/D)/D. Split at x = D to verify this. For the normalized model count take A = c_V. The limiting second moment is π A²/2 in dimension one and 2 A² in dimension two. Both exceed A². With D equal to one plus the absolute limiting third moment, divided by this variance, the lower bound on the expectation is eventually positive. This part of the proof does not need moment determinacy.

## Optimality on the arithmetic sample

The test is the indicator that the central count divided by J exceeds c_V. It is independent of the divergent positive multiplier. The threshold for violating a proposed bound can depend on that multiplier. The proof first transfers the lower bound on positive excess through (visittransfer), using the fact that the positive part is 1-Lipschitz. Cauchy–Schwarz then gives a contradiction since the weighted mean of the reciprocal multiplier tends to zero. This argument proves sharpness without having to establish the exact limit in (positive) first.

## A direct bound for (visitmoment)

Three deterministic majorants suffice for the arithmetic count. The number of terminal times is at most 9 + log(T+1), hence at most 10 J. This bound is sufficient after normalization. The stronger O(1) bound in the paper for the Lᵖ norm of the terminal contribution uses the atom estimate and is not needed here. Before those times the q-th power of the number of failed matches is at most 1 plus the sum of j^q over the failed times, by considering the last failure. The resulting expectation is bounded by an exponentially decaying series.

For a shift of length n, the normalized q-th power x of the model count at the translated target is at most 32^n + 2^(−n) x². Only finitely many shifts need the second term for a fixed horizon, since x ≤ T^q. The second term is summed by the geometric estimate and the model bound at order 2q. This uses a single fixed exponential moment of the shift for every q and handles its full dependence on the path.

## A rate for the transfer of moments

For each integer p ≥ 1 and fixed q the difference of the q-th moments after division of each count by J is O(J^(−p/(2(q+p)))). This estimate compares the arithmetic and Poisson counts. It does not bound the distance to the limiting law. The proof splits the two normalized counts at J^(1/(2(q+p))). Below this level use the Lipschitz bound for the q-th power and (visittransfer). Above it use the moment of order q+p. Since p is arbitrary, the saving can approach one half for every fixed order.

## Central laws

The method of moments is proved from a uniform Taylor remainder and Lévy's theorem. The limiting measures are mathlib's Gaussian (pushed forward by the scaled absolute value) and exponential distributions. The events may follow any target with uniformly bounded discrepancy from jm. We allow all the data of each row, including the bounded perturbations, to vary.

## Switching between moving targets

We include the square-root term in the finite set of powers. With this convention the largest exponent of disagreement is exactly 1/2 for different leading vectors, so a change of group cannot survive inside a block. For a failed switch we multiply the normalized displacement by the ratio of the square root of the gap to the dominant power of the preceding time. The ratio tends to zero and the rescaled vector has a nonzero limit. Positive definiteness then gives decay without a uniform eigenvalue estimate.

## Tests of several moving targets

The class of time tests includes bounded nonnegative measurable functions continuous at almost every interior point. At order q+1, the normalized error from repeated times is bounded by a constant times the normalized moment of order q divided by log(T+1). This closes the induction even when two targets agree at some of the times. The final identification of the record integrals with the stated transforms is a separate step.

## Uniform arithmetic transfer for simultaneous visits

The quantitative comparison for powers of counts divided by J extends to a finite sum of counts with separate bounded nonnegative weights. Its power saving is unchanged for a fixed number of targets. The limiting argument uses only the common bound for the rounding errors and the a.e. continuity of the tests at the record heights.

## A recurrence instead of an enumeration of record partitions

A terminal test depending on the last letter and current height records the contribution of the rest of the block. The two orders of integration isolate the contribution of a new record and that of a short gap. This removes the need to sum first over all partitions of the word into record blocks. The terminal test may have either sign.

## A direct proof of the one-curve gamma law

The recursion closes simultaneously for all terminal powers u^r. The induction moves one factor of the height back one letter for each short gap. This proves the gamma moments and weak limit without needing the joint Laplace transform. All lower powers in the expansion are allowed and the rounding error need only be uniformly bounded.

## Summation and jump points

Testing the last-letter recurrence with a resolvent produces a telescoping cancellation. The resulting Volterra equation has a merely integrable coefficient. An absolutely continuous integrating factor proves the exponential formula, so jumps of the tests require no special convention in that step.

## Extending convergence of Laplace transforms

The Taylor remainder bound and convergence of fixed moments first give a common transform on a small negative interval. The first absolute moment gives tightness. For each cluster law we can therefore apply real analytic uniqueness to its transform on the negative half-line. For distinct leading vectors the overlap matrix reduces to the identity and the exponent integrates explicitly.

## Independence of the moving gamma limits

The condition that the leading displacements be distinct already makes the overlap matrix diagonal. The lower powers and any uniformly bounded rounding errors can therefore be retained in the last assertion of Theorem 1.3. We use a first moment bound for tightness and the factorized Laplace transform for uniqueness. No factorization on the arithmetic sample is assumed.

## Uniform inversion in §10

The overlap matrix is the integral of partition matrices. Its quadratic form is thus an integral of sums of squares, also for identical curves. A vector in the kernel of the pencil at a nonpositive argument has zero weighted square norm. Substitution then gives the zero vector, without any division by an individual weight or any assumption of distinct targets. To continue the Laplace transform, we invert a matrix of continuous functions on the compact box of all admissible weights. Integration against the probe is a bounded linear functional there. This gives analyticity of the integrated expression without differentiating time-dependent inverse entries under the integral. The same proof covers bounded nonnegative measurable tests with a null set of discontinuities in the open unit interval.

## Topology of the limit in §10

[MassEmbedding](../PolynomialVisits/MassEmbedding.lean) embeds finite measures on any second-countable compact Hausdorff space as a closed subspace of a countable product, using the mass and integrals against a fixed dense sequence of continuous functions. [MassBorel](../PolynomialVisits/MassBorel.lean) proves that the Borel sigma algebra of weak convergence coincides with the existing measurable structure on finite measures. Consequently the empirical laws and their limit in §10 use this same measurable space. The mass sublevels are compact and the first arithmetic moment gives tightness.

## Joint moments at discontinuous tests

Approximate a nonnegative test from below by the infimum of its values plus an increasing multiple of the distance. Apply the same construction to its complement in a constant bound to obtain upper approximants. Each record time is one of finitely many continuously distributed coordinates. Consequently the two moment formulas converge to the same integral, even if the tests disagree at discontinuities or endpoints. This argument identifies the moments of the limiting measure itself. The [polarization identity](../PolynomialVisits/Polarization.lean) only calls for sums of nonnegative tests and allows repetitions in an arbitrary finite list.

## Independence of whole restrictions

A single independence statement covers simultaneous restrictions in both time and target. Take finitely many sets of time-label pairs whose time sections have boundaries of zero Lebesgue measure. If at every time the active labels of any two different sets have zero cross-overlap, the associated restrictions of the limiting measure vector are independent. To see the factorization, keep one probe in the equation for the inverse. The partial response agrees with the full response on the active coordinates of this probe, which suffices for uniqueness and hence additivity of the Laplace exponent. This also applies to the whole measures restricted to disjoint time intervals.

## Consequences at degree two

The last-record recurrence directly gives a quadratic form in the constant test weights. Its diagonal values give the variances, and polarization gives the covariance of every pair. No differentiation of a limiting Laplace transform is needed. When the coefficients agree, the difference has zero second moment and the limiting total masses are almost surely equal, independently of any bounded rounding discrepancies.

## §3. A common margin for both changes of law

For the local normalizer, taking the no-root event alone can fail at a small prime dividing every value. We use the cube of valuations with maximum strictly below ⌈2C⌉ + 1. Its mass is at least one half when the tail constant is C. Thus arbitrary bounded negative coefficients cost a fixed factor even at those primes. The positive part of the exponent on the multiplicity coordinates remains the only constraint. Compactness gives a single margin δ for the two auxiliary powers once 2γ ≤ δ. The law and all constants are uniform in the translations of the polynomials.

## §3. Arithmetic localization in a half-space

Only the upper bound v · k ≤ D t enters the treatment of the event that the discrepancy exceeds t². All smaller shells are estimated under the arithmetic exponential weight. This gives (tiltlocal) on a half-space for each tilt, including zero on the whole lattice. The model estimate is unrestricted. In the intermediate bounds the tilt is allowed to be independent of the projection used for the atom. That distinction matters when passing to quotient projections across independent families.

## §3. Quotient projections and arithmetic weights across families

The tilted arithmetic weights need not be probabilities. Scaling each to unit mass and cancelling the product of the masses extends the projection argument without any bound on the normalizing factors. A zero factor contributes zero everywhere. We restrict each arithmetic component to discrepancy at most t². One global estimate removes the exception after all families have been combined. This keeps the one-sided restriction on v · k in the full projection and avoids imposing a condition on the individual components of the level.

## §4, large powers and first occurrences

An occurrence with multiplicity earns a fixed amount per copy plus a bonus for the first copy. The selection argument loses at most the value of one item. Putting the bonus on the first copy pays for all distinct-prime coordinates at once. The geometric series only needs an upper bound below one on exp(A)/p, where A prices the repeated copies. The bonus can be any fixed nonnegative number. This removes the use of Cauchy–Schwarz between the radical and prime-power estimates in the arithmetic moment step.

## §4, the change of law at large discrepancy

The proof allows every exponent q > 1 for the moment of the normalized exponential. Write a for its logarithm, c for a positive exponential rate for D, and w for a nonnegative cutoff. Then a + ((q−1)/(2q)) cD is at most w or at most max(qa,cD) − ((q−1)/(q+1)) w. This elementary estimate handles the factor 1+D. Choosing w proportional to t² log(2+t²) retains the atom bound at all levels. The extra margin is measured on each family separately in `Deeper.price`.

## §4, an enlarged moment domain and a direct logarithmic comparison

The sufficient scalar bound on Λ in (tiltcond) can use σ/(4rB) in place of σ/(16rB) for σ ≤ 1. See `Blocks.four_suffices` and `Blocks.sixteen_suffices`. More generally, assume Λ < log p₀ and impose the stronger bound only on each family's own contribution, using its own number of coordinates. Compactness supplies a common q > 1 in `Blocks.compact_deeper`. For a normalized model mass μ and the unnormalized arithmetic mass ν = μ exp(f), let Z be the total mass of ν. The elementary tangent bounds for exp(−f) and exp(f−log Z) give −∑ μ |f| ≤ log Z ≤ ∑ ν |f|. This avoids a separate lower bound by discarding large discrepancies. The proof checks positivity of Z before taking logs.

## §4, the Gaussian estimate

The coordinate exponential moments already suffice for (gausstail). The proof sums the exponentials of rescaled coordinate contributions and allows an additive constant in the centered log transform. This avoids differentiating any characteristic function. The optimized tilt is zero at the mean. The bound also holds for the model.

## Local normal approximation with a shift

The one-prime comparison retains the exact tilted first moment in the phase. The proxy for the second moment counts first occurrences separately. Its error has a summable term O(1/p²) and a term O(1/p) supported on the carrier. This permits simultaneous roots at the exceptional primes. The wave remainder is bounded by an absolute multiple of the third moment, without a further exponential moment.

## Retaining the phase in Fourier inversion (§§4 and 8)

The proof of the characteristic function estimate uses direct comparison of the local transforms on the whole fundamental cube. A zero/single-hit pair supplies a common damping factor for both terms of each comparison. The replacement of the quadratic form is delayed until after multiplication. This gives one estimate for a full sample and an increment, including the bounded primes. The logarithmic term is charged to exceptional primes. It only enters the first-order phase and the quadratic error.

## A real-part argument for (localmodel)

At the nominal saddle the possible error O(log(2+t)) in the mean affects the real part through 1−cos. The loss is therefore quadratic. A single integrable polynomial times a Gaussian gives the full relative O(t⁻¹ᐟ²) rate. This avoids computing derivatives of the infinite local generating functions or evaluating separate shifted Gaussian integrals. With bounded exceptional sum the same inversion works off the saddle, and the same damping gives the translation bound for increments.

## Boundary transfer and translations (§4)

A closest lattice point to the exterior endpoint, among window points in the coordinate rectangle, has an exterior neighbor. This yields a boundary witness in either direction without fixing a path. The estimate for the weighted model translates also gives a bound for the difference between two model atoms after the exponential factor is restored. The bound is linear in the translation length and uniform in its size.

## Finite differences of the weights (§4)

At k, change measure by the saddle vₖ and apply the translation estimate to k and its neighbor under this same measure. Undoing the tilt compares the original model atoms. The relative local theorem at each point then gives a one-sided difference bound for their weights. Discrete summation by parts gives the endpoint estimate on each fiber, even on a side of length one. This proof uses only the local inverse of the limiting gradient. It avoids differentiating K or the determinant in the weight.

## A wider sufficient condition for the O(η) replacement in Theorem 4.1

The published estimate for replacing K by tΨ costs O(η+η² log(2+t)) when η² log(2+t) ≤ 1 and improves to O(η) when the lower cutoff is at least L². The O(η) conclusion holds more generally if the sum of 1/p over active primes dividing a carrier is bounded in each block. This includes fixed resultants all the way down to the last cutoff. The argument also allows carriers that omit common-root-free factors. The extra linear charge for multiplicity comes from valuations at least two. At primes with multiple roots across coordinates and only first hits, the linear terms cancel exactly.

## First visits and both differences in §8

For the event of ever hitting a tube, partition by the first hit. A sufficiently long remaining increment has a uniformly positive probability of giving a terminal value in a slightly larger tube. First-hit events use only the past, so the resulting contributions sum to at most a constant times the terminal tube probability. For the last bounded number of dates use their point probabilities directly. This method dispenses with the maximal inequality for the centered process.

For j < l and r = l−j, expand **both** differences in the second moment. One term has a first difference of the atom at j and a first difference of the increment atom. The other has a second difference of the increment atom. The Fourier proof gives the latter with the square of the translation times r^(−3/2). Since r ≤ H, both terms together, after multiplication by √H, cost O(min(r^(−1/2), w² r^(−3/2))). A multiple of the first difference of R√r/(R+√r), R ≥ max(1,|w|), majorizes this minimum. The sum telescopes. This gives O(JR/√H) for the second moment, removing the harmonic loss.

## A random displacement at the shorter scale (§8)

For |w| ≤ 2^p, split w as ±2^(p−1) and a remainder of modulus at most 2^(p−1). The sign can depend on the entire model and arithmetic paths. At each step sum the two branch energies to bound the selected energy. The triangle inequality in mean square now gives a bound O(J·2^p·(p+1)²/√H). Choose the least p with (p+1)·2^p ≥ D(1+log J), with D a fixed sufficiently large constant. The exponential tail with exponent x log(2+x) then suffices even at this smaller displacement. The abstract comparison has error O(J^(−1/4) √(L(1+log L))) for L = 1+log J in place of O(J^(−1/4) L^(3/2)). It applies unchanged to complex tests.

## Proposition 8.1 on the integer sample

Both inequalities hold with the new error term, uniformly for **all** real starting times T ≥ J, including the bounded range. For a long increment of duration r the Gaussian on |k−rm| ≤ 2√r is bounded below after normalization. The number of integers in that interval is at least √r. This proves the positive return probability in the first-visit proof. For both actual and model atoms the exceptional-set estimate follows from (tiltlocal) at zero and the simultaneous agreement at the first time. The only required bound on the exceptional primes is `Covered` at the last cutoff. The constant for the unweighted result is independent of b.

## Prefixes and variable weights in the averaged tests (§11)

The two errors in (equiv) and (equivsq) have explicit coefficients 2√C+1 and C+4√C+2, where C bounds the squared error in (alternating). The proof retains the parity imbalance, which is between −1 and 0. No density estimate for squarefree values is used. Even the test weight may vary with X, provided it is fixed across the cutoffs used at that X.

## A single weight in (collision)

The mean of the weights WW′ and ff′ has modulus at most one. Testing with this one weight at level zero of the count difference retains the equality of signs exactly. The change works both for independent copies and for fixed coprime translates on one sample. In the latter case the argument permits any complex joint weight of modulus at most one multiplied by the product of the Liouville signs in the second term.

## Predicting the small-prime sign

The error in the optimal success probability lies between zero and half the total variation sum used in Theorem 11.1. The proof needs neither a conditional distribution at an empty level nor a measurable choice of predictors. Near parity the remainder beyond the discrepancy is at most `2 b |t|³ exp(|t|) / √j`.

## Periodic weights and arbitrary higher valuation signs

The remaining interval length controls the sieve. Keeping the auxiliary period in the CRT calculation avoids changing the polynomial separately on each root class. This gives a relative error at most `35 loss` times the density for any nonnegative coprime periodic weight, including density zero, and any real list test bounded by one. For the one-polynomial product model a factor bounded by one which takes values 1 and −1 at orders 0 and 1 already gives decay. The proof uses those two atoms and one uniform bound on the higher powers.

## An explicit rate before the large-square correction

For each η and A positive and all sufficiently large j, the bound is at most `exp(−(η/4000) j exp j)` for all sufficiently large X, uniformly over complex coefficient sequences with modulus at most A^Ω. Only support on the indicated rough divisors contributes. Higher valuations in the local test may be assigned arbitrary real values in [−1,1] if the first two values are 1 and −1. The proof uses the elementary reciprocal-prime inequality already established in the project.

## All separable linear and quadratic polynomials in the squarefree estimate

The full squarefree version of (removed) works for every polynomial in the paper's class of degree at most two. If |P(n)| ≤ (DX)² and p² divides a nonzero value, then p ≤ DX. Weighting the class counts by log z and applying the reciprocal-prime inequality and Chebyshev's bound gives an error O(P,j)(1/log z) at each fixed j. The absolute coefficient sum over rough divisors of one value is bounded by (1+A)^Z. These estimates give twice the previous explicit bound once X is sufficiently large.

## A single divergent subseries in the signed divisor criterion

The argument for (unknown) needs only one set of indices of divergent reciprocal sum. It does not require separate information on even and odd indices, because the hypothesis controls the absolute value of a signed expectation. More generally, at level bj it would imply vanishing of the full sign mean for any admissible P with weight one, or for degree at most two with squarefree weight. Both upper limits are taken in the extended reals, X first. None of these implications proves cancellation on the large divisors.

## A common bit at the last threshold

The law of the endpoint is supported on even counts. The target uses the actual shifted mean, with correction (1−exp(−2M))/2. The entropy is at least log 2 − exp(−2M). Total variation is at least (1−exp(−2M))/2. Both conclusions coexist with a uniform bound on the sum of the relative entropies. This example uses a probability model only.

## Explicit applications in §§1 and 11

Both introductory constants are calculated for the actual pair n²+1, (n+1)²+1. The proof of (intro2) uses the identity covariance and the exact central level. The frequency bound outside T/√j of parity has the error term exp(−bT²/(2π²)). The positive-level criterion applies to the real part of any complex weight of modulus at most one, allowed to vary with X.

## Differences of nested prime slices

The proof of `Blocks.slice_diff` now separates the finite-set identity from the observation times. For arbitrary nested finite sets $U\subseteq V\subseteq W$ and any abelian group, `Blocks.subtract_subset` subtracts the sum on $U$ from the sum on $V$ after projecting the same data from $W$. Then `Blocks.cutSum_difference` applies that identity to the prime cutoffs. The proof no longer asks the kernel to identify two expanded sums over dependent subtypes by reduction inside a cancellation rule. The statement of the slice identity and all paper hypotheses are unchanged.

Theorems 1.1–1.3, Corollary 1.4, Lemma 2.1, Proposition 3.1, Lemma 5.1, both lemmas in §6, Proposition 7.1 and Theorems 7.2, 10.1 and 11.1 are proved. The mixed projection, variation and Stein results apply to any fixed positive number of independent samples. This includes (weightedtv), (weightl2), (unwl2), (transfer) and (visittransfer). The estimates (localfacts), (exceptionalp), (actualmom), (actualtail), (pcmax), (pclip), (pctail), (pcllt), (rowvis) and the model Bessel estimate are proved. The simultaneous coupling, (sameshift), (dtail) and (tiltlocal) hold for arbitrary independent families, with (defect), (Eun) and (Dmoment) for each family. Equations (steinsign), (strongfreq) and (band) are also proved. Both halves of (visitmoment) are proved at every order, as are the bound for repeated times and both simplex asymptotics. For central targets all moments converge in the model and on the arithmetic sample with any uniformly bounded perturbation of the target. The arithmetic central distribution limits in Theorem 1.3 are proved. For moving targets, the arithmetic moments of any sum of tested masses converge to the record integrals. A single moving target has the gamma limit, with all moments. Distinct leading displacements give the joint product of the gamma laws. The full Laplace formula holds for all the tested masses. The random measures converge jointly in law in the weak topology. Their tested masses converge in all joint moments, also at step functions. The groups with different leading displacements are independent in the limit, as are restrictions to disjoint time intervals. In (tiltlocal) a one-sided range suffices on the arithmetic side. Proposition 4.2 is proved, including the Gaussian bound at all levels. Theorem 4.1 is proved, including the replacement of the exact transform by its leading term. Proposition 8.1 is proved for polynomial values with an improved logarithmic factor. All sixteen numbered results are proved. The applications in §11 are proved with the stated open hypotheses preserved. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
