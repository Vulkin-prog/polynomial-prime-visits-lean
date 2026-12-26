module

public import PolynomialVisits.CoordinateTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coordinate means differ from their Poisson rates by a bounded amount -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

variable {A α : ℝ} (hd : Carrier P s d) (ha : 0 ≤ A) (hr : log d ≤ A * L)

open MeasureTheory ProbabilityTheory

variable {F : ℝ} {a₀ n₀ h₀ : ℕ} (Hf : RateError P B F)
  (hα : 0 ≤ α) (hα' : α ≤ 1) (hn : (n₀:ℝ) + α ≤ M) (ha₀ : 1 ≤ a₀)

theorem linear_center {u y D₀ : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hh : ∀ θ : ℝ, |θ| ≤ 1/4 → 1 + θ*(y-u) ≤ exp (θ^2*u + 32*C*|θ|) + |θ| * D₀) :
    |y-u| ≤ 2*(1+32*C)+D₀ := by
  let r := 1/(4+u+32*C)
  have hr : 0 < r := by unfold r; positivity
  have hw : r * (4+u+32*C) = 1 := one_div_mul_cancel (by positivity)
  have hs : r ≤ 1/4 := by nlinarith
  have he : |r^2*u+32*C*r| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show r^2 ≤ r by nlinarith)) hu]
  have hv : exp (r^2*u+32*C*r) ≤ 1+2*r*(1+32*C) := by
    have hl := (abs_le.mp (abs_exp_sub_one_le he)).2
    rw [abs_of_nonneg (by positivity)] at hl
    have h₁ : r*u ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₁ hr.le]
  have h₁ := hh r (by rwa [abs_of_pos hr])
  have h₂ := hh (-r) (by rwa [abs_neg,abs_of_pos hr])
  rw [abs_of_pos hr] at h₁
  rw [abs_neg,abs_of_pos hr,neg_sq] at h₂
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hr <;> linarith

def distanceMoment (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  exponentialCost (distanceRate ι C σ B) (distanceFactor C σ B)

def centerCost (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  2*(1+32*C) + powerCost 1 (distanceRate ι C σ B/2) * distanceMoment ι C σ B

def actualMean {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (i : ι) := average E (fun x ↦ (vector P s L B t m x i:ℝ))

omit [Fintype ι] in
theorem actualMean_hits (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (i : ι) :
    actualMean P s E L B t m i =
      average E (fun x ↦ hits i (m i) (listing P s (observed L t B) x)) := by
  simp only [actualMean,vector_hits]

include H hv hm hz hb in
theorem Prescription.mean_rate (ht : t ≤ M) (m : ι → Bool) (i : ι) :
    |actualMean P s (conditioned P s N (frozen L M) v) L B t m i -
      modelRate (P i) (exp L) B t| ≤ centerCost ι C σ B := by
  obtain ⟨R,_⟩ := H.construct B
  have hd := H.dmoment R hv hb (by linarith) hz (by norm_num : (0:ℝ) ≤ 1)
  simp only [Real.rpow_one] at hd
  rw [actualMean_hits,←intensity_eq]
  refine linear_center H.scale.roots.pos (sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) ?_
  exact fun θ hh ↦ matched_linear R H.scale.roots
    (observed_mono (by linarith [H.scale.length]) ht) i (m i) hh hd

end
end
end PolynomialVisits.Valuations
