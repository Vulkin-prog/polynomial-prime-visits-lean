module

public import PolynomialVisits.SmallBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-scale logarithmic remainder for one prime -/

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

variable {τ B₁ y : ℝ}


variable (hr : 0 ≤ r) (hr' : r ≤ 1/8) (hθ : tiltRadius θ ≤ r)

theorem log_cost {z v b : ℝ} (hb : 0 < b) (hz : 1/b ≤ z) (hu : |z-1| ≤ v) :
    |log z-(z-1)| ≤ b*v^2 := by
  have hp := (by positivity : 0 < 1/b).trans_le hz
  have hv : z⁻¹ ≤ b := by
    rw [←one_div,div_le_iff₀ hp]
    rw [div_le_iff₀ hb] at hz
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hp))]
  refine le_trans (b := z⁻¹ * |z-1|^2) ?_ (mul_le_mul hv
    (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity) hb.le)
  rw [sq_abs,show z⁻¹ * (z-1)^2 = z-1-(1-z⁻¹) by field_simp]
  linarith [one_sub_inv_le_log_of_pos hp]

include hr' hθ in
theorem tiny_inside (L t : ℝ) (m : ι → Bool) : Inside L t m θ (1/8) (1/4) := by
  refine ⟨hθ.trans hr',by norm_num,le_rfl,fun p hp _ ↦
    ((lambda_bounds _ _).2.trans (hθ.trans hr')).trans ?_⟩
  have hh := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at hh
  have he : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  linarith

def logCost (ι : Type*) [Fintype ι] (C : ℝ) :=
  baseCost C (1/8) * (smallBaseCost ι C)^2 + smallCost ι C

theorem logCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) :
    0 ≤ logCost ι C :=
  add_nonneg (mul_nonneg (baseCost_pos ..).le (sq_nonneg _)) (smallCost_nonneg _ hc)

include hr hr' hθ H hp₁ hot hd in
theorem RootLimit.small_log (m : ι → Bool) :
    |primeK P s L t m θ p - weightedRate P p (increments θ)| ≤
      logCost ι C * (r*(1/(p:ℝ)^2) + r^2*blemish d p) := by
  have he := ((tiny_inside hr' hθ L t m).local_base H hp₁ s).1
  have h₀ := log_cost (baseCost_pos ..) he (H.small_linear (m := m) hp₁ hot hd hr hr' hθ)
  rw [primeK,logCost,add_mul]
  refine (abs_sub_le _ (normalization P s p (primeBias L t m θ p) - 1) _).trans
    (add_le_add (h₀.trans ?_) (H.small_base hp₁ hot hd hr hr' hθ))
  have hl := blemish_nonneg d p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_trans (mul_le_mul_of_nonneg_right (by nlinarith : r^2 ≤ r)
      (by positivity : 0 ≤ 1/(p:ℝ)^2)) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hl)))
    (mul_nonneg (baseCost_pos ..).le (sq_nonneg _)))
  ring

end Valuations

end
end
end PolynomialVisits
