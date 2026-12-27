module

public import PolynomialVisits.SmallLog
public import PolynomialVisits.PrimePool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summed transform error on a finite set of active primes -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable (H : RootLimit P C) (h : Inside L t m θ R δ) (hp₁ : p.Prime)
  (hot : cutAt (exp L) t < (p:ℝ)) (hd : Carrier P s d)
  {ξ : ι → ℝ} {Y U D : ℝ} {f : (ι → ℕ) → ℝ}

variable {τ B₁ y : ℝ} (G : Pool P s L t m θ T C R δ τ D w)


variable (hr : 0 ≤ r) (hr' : r ≤ 1/8) (hθ : tiltRadius θ ≤ r)

def rowPressure (P : ι → ℤ[X]) (θ : ι → ℝ) :=
  ∑ i, multiplicity P i * increments θ i

def rowLogCost (ι : Type*) [Fintype ι] (C D : ℝ) :=
  logCost ι C * (2+D) + Fintype.card ι * D * 2

include G hr' hθ in
theorem Pool.row_approx :
    |(∑ p ∈ T, weightedRate P p (increments θ)) - τ * rowPressure P θ| ≤
      Fintype.card ι * D * 2 * r := by
  have he : (∑ p ∈ T, weightedRate P p (increments θ)) - τ * rowPressure P θ =
      ∑ i, (Valuations.intensity P T i - multiplicity P i * τ) * increments θ i := by
    unfold weightedRate rowPressure
    rw [sum_comm,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intensity_sum,←sum_mul]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun _ ↦ D*(2*r)) fun i _ ↦ ?_)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring))
  rw [abs_mul]
  exact mul_le_mul (G.intensity i) (increments_le hr' hθ i) (abs_nonneg _) G.size

include G hr hr' hθ in
theorem Pool.small_log :
    |cumulant P s L t m θ T - τ * rowPressure P θ| ≤
      rowLogCost ι C D * (r + r^2*w) := by
  have hp := G.roots.pos
  have hc := logCost_nonneg ι hp
  have hw := zero_le_one.trans G.multiplier
  have hd' := G.size
  obtain ⟨d,hd,he⟩ := G.exceptional
  have hs := squared_reciprocals (T := T) (by norm_num : (0:ℝ) < 1)
    (fun p hx ↦ by exact_mod_cast (G.prime p hx).one_le)
  rw [div_one] at hs
  have hh : |cumulant P s L t m θ T - ∑ p ∈ T, weightedRate P p (increments θ)| ≤
      logCost ι C * (r * 2 + r^2*(D*w)) := by
    rw [show cumulant P s L t m θ T = ∑ p ∈ T, primeK P s L t m θ p from
      sum_attach T (primeK P s L t m θ),←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans (sum_le_sum (fun p hx ↦ G.roots.small_log (G.prime p hx)
      (G.active p hx) hd hr hr' hθ m)) ?_
    rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs hr)
      (mul_le_mul_of_nonneg_left he (sq_nonneg _))) hc
  refine (abs_sub_le _ (∑ p ∈ T, weightedRate P p (increments θ)) _).trans
    ((add_le_add hh (G.row_approx hr' hθ)).trans ?_)
  rw [rowLogCost,add_mul _ (Fintype.card ι * D * 2)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity)) (by positivity))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  nlinarith only [mul_nonneg hd' hr,show 0 ≤ r^2*w by positivity]

end Valuations

end
end
end PolynomialVisits
