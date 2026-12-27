module

public import PolynomialVisits.WaveMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Drift, quadratic term and cubic moment at a single active prime -/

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

def signal (m : ι → Bool) (p : ℕ) (ξ : ι → ℝ) (u : ι → ℕ) :=
  toRealVec (score m p u) ⬝ᵥ ξ

def signalMean (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) (ξ : ι → ℝ) :=
  ∑' u, localLaw P s L t m θ p u * signal m p ξ u

def proxy (P : ι → ℤ[X]) (p : ℕ) (θ ξ : ι → ℝ) (n : ℕ) :=
  ∑ i, (hitRate P p i:ℝ) * (exp (θ i) * (ξ i)^n)

def absoluteFee (ι : Type*) [Fintype ι] (C R δ : ℝ) (n : ℕ) :=
  2*testBound ι C R δ n + tiltedAmount ι C R

theorem absoluteFee_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hδ : 0 < δ)
    (R : ℝ) (n : ℕ) : 0 ≤ absoluteFee ι C R δ n :=
  add_nonneg (mul_nonneg (by norm_num) (testBound_nonneg ι hc hδ R n))
    (tiltedAmount_nonneg ι hc R)

theorem proxy_nonneg (P : ι → ℤ[X]) (p : ℕ) (θ ξ : ι → ℝ) : 0 ≤ proxy P p θ ξ 2 :=
  sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (exp_pos _).le (sq_nonneg _))

include H hp₁ h in
theorem Inside.proxy_le (s : ι → ℤ) (ξ : ι → ℝ) (n : ℕ) :
    |proxy P p θ ξ n| ≤ tiltedAmount ι C R * tiltRadius ξ ^ n / p := by
  rw [tiltedAmount,mul_assoc _ (exp R)]
  refine weightedRate_le (ξ := fun i ↦ exp (θ i) * (ξ i)^n) H hp₁ s (fun i ↦ ?_)
  rw [abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans ((coord_radius θ i).trans h.size)))
    (pow_le_pow_left₀ (abs_nonneg _) (coord_radius ξ i) n) (by positivity) (exp_pos _).le

theorem signal_bound (m : ι → Bool) (p : ℕ) (ξ : ι → ℝ) (n : ℕ) (u : ι → ℕ) :
    |signal m p ξ u ^ n| ≤ tiltRadius ξ ^ n * (high u:ℝ) ^ n := by
  rw [abs_pow,←mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (score_bound m ξ p u) n

include H hp₁ h hot hd in
theorem Inside.signal_moment (ξ : ι → ℝ) (hn : 0 < n) :
    Summable (fun u ↦ localLaw P s L t m θ p u * signal m p ξ u ^ n) ∧
    |(∑' u, localLaw P s L t m θ p u * signal m p ξ u ^ n) - proxy P p θ ξ n| ≤
      testBound ι C R δ n * tiltRadius ξ ^ n * blemish d p := by
  simpa only [firstMean,weightedRate,signal,score_unit,proxy] using
    h.local_test H hp₁ hot hd hn (pow_nonneg (radius_pos ξ) n) (signal_bound m p ξ n)

include H hp₁ h hot hd in
theorem Inside.absolute_moment (ξ : ι → ℝ) (hn : 0 < n) :
    Moment (localLaw P s L t m θ p) (fun u ↦ |signal m p ξ u| ^ n)
      (absoluteFee ι C R δ n * tiltRadius ξ ^ n / p) := by
  let g (u : ι → ℕ) := |signal m p ξ u| ^ n
  have hg (u : ι → ℕ) : |g u| ≤ tiltRadius ξ ^ n * (high u:ℝ)^n := by
    simpa only [g,abs_pow,abs_abs] using signal_bound m p ξ n u
  have hr := pow_nonneg (radius_pos ξ) n
  have he := h.local_test H hp₁ hot hd hn hr hg
  have hu := h.firstMean_bound H hp₁ s (f := g) (Y := tiltRadius ξ ^ n)
    (fun i ↦ by simpa [high_firstHit] using hg (firstHit i))
  have hl := mul_le_mul_of_nonneg_left (blemish_le hp₁ d)
    (mul_nonneg (testBound_nonneg ι H.pos h.slack R n) hr)
  exact ⟨he.1,by
    unfold absoluteFee
    change (∑' u, localLaw P s L t m θ p u * g u) ≤ _
    simp only [div_eq_mul_inv] at hu hl ⊢
    linarith only [(abs_le.mp he.2).2,(abs_le.mp hu).2,hl]⟩

include H hp₁ h hot hd in
theorem Inside.signalMean_estimate (ξ : ι → ℝ) :
    HasSum (fun u ↦ localLaw P s L t m θ p u * signal m p ξ u)
      (signalMean P s L t m θ p ξ) ∧
    |signalMean P s L t m θ p ξ - proxy P p θ ξ 1| ≤
      testBound ι C R δ 1 * tiltRadius ξ * blemish d p ∧
    |signalMean P s L t m θ p ξ| ≤ absoluteFee ι C R δ 1 * tiltRadius ξ / p := by
  have he := h.signal_moment H hp₁ hot hd ξ (by decide : 0 < 1)
  have hu := h.proxy_le H hp₁ s ξ 1
  simp only [pow_one] at he hu
  have hl := mul_le_mul_of_nonneg_left (blemish_le hp₁ d)
    (mul_nonneg (testBound_nonneg ι H.pos h.slack R 1) (radius_pos ξ))
  refine ⟨he.1.hasSum,he.2,?_⟩
  unfold signalMean absoluteFee
  simp only [div_eq_mul_inv] at hu hl ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he.2).1,(abs_le.mp he.2).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2,hl]

end Valuations

end
end
end PolynomialVisits
