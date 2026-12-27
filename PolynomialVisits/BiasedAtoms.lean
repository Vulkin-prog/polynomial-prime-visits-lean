module

public import PolynomialVisits.BiasedPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All three atom bounds under the tilted model, with any independent projection -/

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

variable {u₀ σ c : ℝ} {d N K p₀ : ℕ}
variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime J (σ/2000) L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {U : T → (ι → ℕ) → ℝ} {D : T → ℝ} {η₀ : ℝ}

variable (h₀ : onset ι J A B F ≤ t) (hT : band L t u₀ ⊆ T)
  (hU : Comparison P s T U D η₀) (hφ : Lifts φ l)
  {a₀ : κ → ℤ}


variable {w₀ : T → ℝ} (hp : ∀ p ∈ T, p.Prime)
  (hw : ∀ p, 1 ≤ w₀ p)
  (hI : Inside L t m θ R δ) (hw₁ : ∀ p : T,
    exp (logRatio L t m θ p) * w₀ p / p.val ≤ ratioCap δ)
  (hj : C ≤ J) (hJ : tiltCost C R (ratioCap δ) ≤ 4*J)

variable (hγ : 2 * rankin u₀ L ≤ δ)

omit [DecidableEq ι] in
theorem biased_product (hp : ∀ p ∈ T, p.Prime) (a : T → ι → ℕ) (γ : ℝ) :
    biasedLaw P s L t m θ T a * exp (γ * log (bill a)) =
      ∏ p : T, reweight P s p (primeBias L t m θ p) (a p) * exp (γ * log p.val) ^ high (a p) := by
  rw [biasedLaw,bill,Nat.cast_prod,log_prod (fun p _ ↦
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp _ p.2).ne_zero)),
    mul_sum,exp_sum,←prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow,log_pow,mul_left_comm,exp_natCast_mul]

omit [DecidableEq ι] in
theorem biased_upper_identity (u₀ : ℝ) (a : observed L M B → ι → ℕ) :
    biasedLaw P s L t m θ (observed L M B) a *
      exp (log (2+u₀)/4 * height (upperList u₀ a)) =
        arrayWeight (biasedPower P s (primeBias L t m θ) (upperTilt L M B u₀)) a := by
  let V (p : observed L M B) :=
    if p.val ∈ above L M B u₀ then log (2+u₀)/4 * high (a p) else 0
  have he : log (2+u₀)/4 * height (upperList u₀ a) = ∑ p, V p := by
    rw [split_sum (show above L M B u₀ ⊆ observed L M B from sdiff_subset) V]
    rw [sum_eq_zero (s := (univ : Finset ↥(observed L M B \ above L M B u₀)))
      (f := project sdiff_subset V) (fun p _ ↦ ite_eq_right (mem_sdiff.mp p.2).2),
      add_zero,height,mul_sum]
    exact sum_congr rfl fun p _ ↦ (ite_eq_left p.2).symm
  rw [he,exp_sum,biasedLaw,←prod_mul_distrib,arrayWeight]
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases hp' : p.val ∈ above L M B u₀
  · simp only [V,biasedPower,upperTilt,hp',ite_true]
    rw [mul_comm (log _ / 4),exp_natCast_mul]
  simp [V,biasedPower,upperTilt,hp']


include H h hf hd ha hr hl hz hu h₀ hT hφ hp hI hj hJ in
theorem biased_atoma (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (biasedLaw P s L t m θ T)
        (fun a ↦ level φ L t m a = k) ≤ concentration l J C R δ := by
  have he (a : T → ι → ℕ) (_ : True) :
      biasedLaw P s L t m θ T a * 1 ≤
        arrayWeight (biasedPower P s (primeBias L t m θ) (fun _ ↦ 1)) a := by
    simp [arrayWeight,biasedPower,biasedLaw]
  simpa using biased_power_peak H hf hd ha hr hl hz hu hT hφ hp
    (w₀ := fun _ ↦ 1) (fun _ ↦ le_rfl) hI
    (fun p ↦ by rw [mul_one]; exact (hI.admitted hp).bound _ p.2)
    hj hJ h h₀ k (fun _ ↦ True) (R₀ := 1) zero_lt_one he (by simp [powerCost])

include H h hf hd ha hr hl hz hu h₀ hT hφ hp hI hj hJ hγ in
theorem biased_atomb (hb : ∀ p ∈ T, log p ≤ L/u₀) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (biasedLaw P s L t m θ T)
        (fun a ↦ level φ L t m a = k ∧ exp (σ*L/100) < bill a) ≤
      loss (σ/2000) u₀ * concentration l J C R δ := by
  refine biased_power_peak H hf hd ha hr hl hz hu hT hφ hp
    (w₀ := fun p ↦ exp (rankin u₀ L * log p.val))
    (fun p ↦ (rankin_local h (hp _ p.2) (hb _ p.2)).1) hI
    (fun p ↦ hI.rankin_ratio (hp _ p.2) hγ)
    hj hJ h h₀ k _ (exp_pos _) ?_ (bill_price h hp hb)
  intro a h'
  change exp _ < (bill a:ℝ) at h'
  have ha' := (lt_log_iff_exp_lt (lt_trans (exp_pos _) h')).mpr h'
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ha'.le (rankin_range h).1.le))
    (((hI.admitted hp).weight H s).pos a)) ?_
  exact (biased_product hp a (rankin u₀ L)).le

include H h hf hd ha hr hl hz hu h₀ hφ hI hj hJ hγ in
theorem biased_atomc (ht' : t ≤ M) (hg : (64*J*(8*B+12))^2 ≤ u₀) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (biasedLaw P s L t m θ (observed L M B))
        (fun a ↦ level φ L t m a = k ∧ u₀ < height (upperList u₀ a)) ≤
      loss (1/8) u₀ * concentration l J C R δ := by
  have hp' : ∀ p ∈ observed L M B, p.Prime := fun _ h' ↦ (mem_observed.mp h').1
  have hs := (band_time (u₀ := u₀) h.length ht').trans
    (band_subset h.length.le hf.base (by linarith [h.size]))
  refine biased_power_peak H hf hd ha hr hl hz hu hs hφ hp'
    (w₀ := upperTilt L M B u₀) (fun p ↦ (upper_tilt_bounds h p).1)
    hI (hI.upper h hγ) hj hJ h h₀ k _ (exp_pos _) ?_ (upper_tilt_cost h hg hf.base)
  intro a h'
  rw [←biased_upper_identity]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h'.le
    (by linarith [h.weight]))) (((hI.admitted hp').weight H s).pos a)

end Valuations

end
end
end PolynomialVisits
