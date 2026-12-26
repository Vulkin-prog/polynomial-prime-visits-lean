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

Both lemmas in §6 and Proposition 7.1 are proved, as are the pointwise entropy inequalities in §7. The simultaneous coupling, remaining analytic estimates and limit laws are open. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
