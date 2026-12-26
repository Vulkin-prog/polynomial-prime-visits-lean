# Changes from version 1

## §6 · Two changes of proof for Lemma 6.1

1. The Poisson mass recurrence shifts the first count in a product law. Transferring a forward difference to the later observation lowers its polynomial degree. Induction gives joint orthogonality and integrability together. This avoids extracting coefficients of an expected infinite series. The generating function is proved separately for every complex argument.
2. Suppose the means are nondecreasing and positive on the window, with slopes at least one and additive error bounded by $E$. Fix any integer $h \ge 1+3E$. Over one such step the means increase by a factor at least $1+1/i$. For a given multi-index let $K$ denote its correlation kernel. Bernoulli's inequality yields
   $$K(i,i+h)^2(1+|\alpha|_1/i) \le 1,\qquad w_i \le 4(1-K(i,i+h)).$$
   For $j \le i$, multiplication by $K(j,i)$ gives the difference of two entries in row $j$. Sum with stride $h$ on the right, and use $w_{i+h} \le w_i$ on the left. At most $h$ entries remain on each side. The resulting bound is $8h$, without separating near and distant times. It applies as soon as the fixed growth condition holds, in any finite dimension.

## §7 · Proof details

The local split for the entropy density allows any threshold factor greater than one. The choice 2 recovers the constants in the text, including zero probability masses.

Lemma 6.1 and the pointwise entropy inequalities are proved. The simultaneous coupling, remaining analytic estimates and limit laws are open. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
