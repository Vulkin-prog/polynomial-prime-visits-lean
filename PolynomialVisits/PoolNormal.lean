module

public import PolynomialVisits.PrimePool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Damped Gaussian approximation over a block of primes -/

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

def resistance (ξ : ι → ℝ) := ∑ i, (1-cos (ξ i))

theorem resistance_nonneg (ξ : ι → ℝ) : 0 ≤ resistance ξ :=
  sum_nonneg fun _ _ ↦ sub_nonneg.mpr (cos_le_one _)

theorem normal_sum {α : Type*} (T : Finset α) (a b : α → ℝ) :
    (∏ i ∈ T, Complex.exp (normalExponent (a i) (b i))) =
      Complex.exp (normalExponent (∑ i ∈ T, a i) (∑ i ∈ T, b i)) := by
  rw [←Complex.exp_sum]
  simp only [normalExponent,sum_sub_distrib,Complex.ofReal_sum,mul_sum,div_eq_mul_inv,sum_mul]

include G in
theorem Pool.resist (ha : 0 ≤ a) (ξ : ι → ℝ) :
    a * (τ/2) * resistance ξ ≤ ∑ p ∈ T, siteDamping P s p ξ a := by
  simp only [siteDamping,←mul_sum]
  rw [mul_assoc, resistance]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum,sum_comm]
  exact sum_le_sum fun i _ ↦ by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (G.ample i) (sub_nonneg.mpr (cos_le_one _))

def priceTwo (ι : Type*) [Fintype ι] (C R δ D U : ℝ) :=
  exp 1 * localQuadratic ι C R δ U * D

def priceThree (ι : Type*) [Fintype ι] (C R δ D : ℝ) :=
  exp 1 * localCubic ι C R δ * D

include G in
theorem Pool.first_normal (ha : 0 ≤ a) (ha' : a ≤ dampingRate ι C R δ)
    (hξ : tiltRadius ξ ≤ U) :
    Damped (poolChar P s L t m θ T ξ)
      (Complex.exp (normalExponent (poolMean P s L t m θ T ξ) (poolPower P T θ ξ 2)))
      (a * (τ/2) * resistance ξ)
      (priceTwo ι C R δ D U * w * tiltRadius ξ^2 +
        priceThree ι C R δ D * τ * tiltRadius ξ^3) := by
  obtain ⟨d,hd,he⟩ := G.exceptional
  have hh := Damped.product T (fun p h ↦
    G.room.site_damped G.roots (G.prime p h) (G.active p h) hd ha' hξ)
  simp only [siteNormal] at hh
  rw [normal_sum T (fun p ↦ signalMean P s L t m θ p ξ) (fun p ↦ proxy P p θ ξ 2)] at hh
  refine hh.mono (G.resist ha ξ) ?_
  simp only [←mul_sum,sum_add_distrib,div_eq_mul_inv,←mul_sum]
  have h₂ := localQuadratic_nonneg ι G.roots.pos G.room.slack R U
  have h₃ := localCubic_nonneg ι G.roots.pos G.room.slack R
  have hn := radius_pos ξ
  unfold priceTwo priceThree
  have hu := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ localQuadratic ι C R δ U * tiltRadius ξ ^ 2)
  have hv := mul_le_mul_of_nonneg_left G.price
    (by positivity : 0 ≤ localCubic ι C R δ * tiltRadius ξ ^ 3)
  exact (mul_le_mul_of_nonneg_left (add_le_add hu hv) (exp_pos (1:ℝ)).le).trans
    (le_of_eq (by ring))

theorem slope_damping (hθ : tiltRadius θ ≤ R) (hb : ∀ i, 1 ≤ multiplicity P i)
    (ha : a ≤ exp (-R)) (hτ : 0 ≤ τ) (ξ : ι → ℝ) (u : ℝ) :
    ‖Complex.exp (normalExponent u (τ * slopePower P θ ξ 2))‖ ≤
      exp (-(a * (τ/2) * resistance ξ)) := by
  rw [Complex.norm_exp,normal_real,exp_le_exp,neg_le_neg_iff,
    show a * (τ/2) * resistance ξ = τ*(a*resistance ξ)/2 by ring]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hτ) zero_le_two
  rw [resistance,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hi := pow_le_pow_left₀ (chord_nn _) (chord_le (ξ i)) 2
  rw [chord_sq,sq_abs] at hi
  have hw := sub_nonneg.mpr (cos_le_one (ξ i))
  have he : a ≤ exp (θ i) :=
    ha.trans (exp_le_exp.mpr (abs_le.mp ((coord_radius θ i).trans hθ)).1)
  exact mul_le_mul (he.trans (le_mul_of_one_le_left (exp_pos _).le (hb i))) (by linarith)
    hw (mul_nonneg (zero_le_one.trans (hb i)) (exp_pos _).le)

theorem Damped.replace_variance {x y z b E : ℝ} {w : ℂ}
    (h : Damped w (Complex.exp (normalExponent x y)) D E)
    (hu : ‖Complex.exp (normalExponent x z)‖ ≤ exp (-D))
    (hv : |y-z| ≤ b) :
    Damped w (Complex.exp (normalExponent x z)) D (E+b) := by
  refine ⟨h.left,hu,?_⟩
  have he := exp_difference h.right hu
  rw [show normalExponent x y - normalExponent x z = -((↑(y-z):ℂ)/2)
    by unfold normalExponent; push_cast; ring] at he
  rw [norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at he
  refine (norm_sub_le_norm_sub_add_norm_sub w (Complex.exp (normalExponent x y)) _).trans ?_
  rw [add_mul]
  exact add_le_add h.dist (he.trans ((le_of_eq
    (show 2*exp (-D)*(|y-z|/2) = |y-z| * exp (-D) from by ring)).trans
      (mul_le_mul_of_nonneg_right hv (exp_pos _).le)))

def priceSecond (ι : Type*) [Fintype ι] (C R δ D U : ℝ) :=
  priceTwo ι C R δ D (U*π) + Fintype.card ι * D * exp R

include G in
theorem Pool.normal (hb : ∀ i, 1 ≤ multiplicity P i)
    (ha : 0 ≤ a) (ha' : a ≤ dampingRate ι C R δ)
    (hu : 0 ≤ U) (hy : y ≤ π) (hξ : tiltRadius ξ ≤ U*y) :
    Damped (poolChar P s L t m θ T ξ)
      (Complex.exp (normalExponent (poolMean P s L t m θ T ξ) (τ * slopePower P θ ξ 2)))
      (a * (τ/2) * resistance ξ)
      (priceSecond ι C R δ D U * U^2 * w * y^2 +
        priceThree ι C R δ D * U^3 * τ * y^3) := by
  have hτ := zero_le_one.trans G.duration
  have hc := (floorRate_pos G.roots.pos G.room.slack R).le
  have hn := ha'.trans ((div_le_self hc
    (show (1:ℝ) ≤ Fintype.card ι + 1 from le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (floorRate_le G.roots.pos G.room.slack R))
  have hg := G.first_normal ha ha' (hξ.trans (mul_le_mul_of_nonneg_left hy hu))
  have he := hg.replace_variance (slope_damping G.room.size hb hn hτ ξ _) (G.power ξ 2)
  have hw := G.multiplier
  have hδ := G.room.slack
  have he₂ := localQuadratic_nonneg ι G.roots.pos hδ R (U*π)
  have he₃ := localCubic_nonneg ι G.roots.pos hδ R
  have hd := G.size
  have hw₀ := zero_le_one.trans hw
  have h₂ : 0 ≤ priceTwo ι C R δ D (U*π) := by unfold priceTwo; positivity
  have h₃ : 0 ≤ priceThree ι C R δ D := by unfold priceThree; positivity
  have hz := radius_pos ξ
  refine he.mono le_rfl ?_
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hξ 2)
    (by positivity : 0 ≤ priceTwo ι C R δ D (U*π) * w)
  have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hξ 3)
    (by positivity : 0 ≤ priceThree ι C R δ D * τ)
  have hk := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hz hξ 2).trans (le_mul_of_one_le_left (sq_nonneg _) hw))
    (by positivity : 0 ≤ Fintype.card ι * D * exp R)
  unfold priceSecond
  linarith only [hi,hj,hk]

end Valuations

end
end
end PolynomialVisits
