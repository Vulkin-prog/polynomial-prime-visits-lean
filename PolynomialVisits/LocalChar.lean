module

public import PolynomialVisits.LocalOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform one-prime comparison with a shifted Gaussian wave -/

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

include h hp₁ H in
theorem Inside.site (s : ι → ℤ) :
    Weight (localLaw P s L t m θ p) ∧ HasSum (localLaw P s L t m θ p) 1 := by
  have hf := primeBias_bounds m h.size L t p
  have ha : exp (logRatio L t m θ p) / p ≤ ratioCap δ := by
    simpa only [exp_zero,mul_one] using h.ratio hp₁
      (mul_nonneg h.slack.le (log_nonneg (by exact_mod_cast hp₁.pos : (1:ℝ) ≤ p)))
  have hb := ratioCap_lt h.slack
  have he := hf.reweight_law H hp₁ s ha hb
  exact ⟨Weight.of_sum (hf.reweight_nonneg H hp₁ s ha hb) he,he⟩

def localQuadratic (ι : Type*) [Fintype ι] (C R δ U : ℝ) :=
  testBound ι C R δ 2 / 2 +
    3 * (absoluteFee ι C R δ 1 + tiltedAmount ι C R * U / 2)^2

def localCubic (ι : Type*) [Fintype ι] (C R δ : ℝ) :=
  (exp 1+4) * absoluteFee ι C R δ 3

theorem localQuadratic_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ)
    (R U : ℝ) : 0 ≤ localQuadratic ι C R δ U := by
  have := testBound_nonneg ι hc hδ R 2
  unfold localQuadratic
  positivity

theorem localCubic_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ)
    (R : ℝ) : 0 ≤ localCubic ι C R δ :=
  mul_nonneg (by positivity) (absoluteFee_nonneg ι hc hδ R 3)

theorem normal_square {b Z : ℝ}
    (hu : 0 ≤ Z) (hz : Z ≤ U) (hy : 0 ≤ Y) (ha : |a| ≤ D*Z/p) (hb : |b| ≤ Y*Z^2/p)
    (d : ℕ) :
    (|a|+|b|/2)^2 ≤ (D + Y*U/2)^2 * Z^2 * blemish d p := by
  have hp := Nat.cast_nonneg (α := ℝ) p
  have hf := mul_le_mul_of_nonneg_left (show Z^2 ≤ U*Z from
    by rw [sq]; exact mul_le_mul_of_nonneg_right hz hu) hy
  have he : |a|+|b|/2 ≤ (D+Y*U/2)*Z/p := by
    refine le_trans (add_le_add ha (div_le_div_of_nonneg_right
      (hb.trans (div_le_div_of_nonneg_right hf hp)) zero_le_two)) ?_
    exact le_of_eq (by ring)
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [div_pow,mul_pow,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (div_nonneg (flag_bounds _).1 hp)) (by positivity)

def siteChar (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) (p : ℕ) (ξ : ι → ℝ) :=
  charValue (localLaw P s L t m θ p) (signal m p ξ)

def siteNormal (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool)
    (θ : ι → ℝ) (p : ℕ) (ξ : ι → ℝ) :=
  Complex.exp (normalExponent (signalMean P s L t m θ p ξ) (proxy P p θ ξ 2))

include H hp₁ h hot hd in
theorem Inside.site_comparison (hξ : tiltRadius ξ ≤ U) :
    ‖siteChar P s L t m θ p ξ - siteNormal P s L t m θ p ξ‖ ≤
      localQuadratic ι C R δ U * tiltRadius ξ ^ 2 * blemish d p +
      localCubic ι C R δ * tiltRadius ξ ^ 3 / p := by
  have hh := h.signalMean_estimate H hp₁ hot hd ξ
  have hu := h.signal_moment H hp₁ hot hd ξ (by decide : 0 < 2)
  have hc := h.absolute_moment H hp₁ hot hd ξ (by decide : 0 < 3)
  have hm := h.site H hp₁ s
  refine (hm.1.wave_gauss hm.2 hh.1 hu.1.hasSum hc (proxy_nonneg P p θ ξ)).trans ?_
  have he := normal_square (radius_pos ξ) hξ (tiltedAmount_nonneg ι H.pos R)
    hh.2.2 (h.proxy_le H hp₁ s ξ 2) d
  unfold localQuadratic localCubic
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [hu.2,he]

end Valuations

end
end
end PolynomialVisits
