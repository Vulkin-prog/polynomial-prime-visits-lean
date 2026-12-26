module

public import PolynomialVisits.SmoothingGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Enough generating pairs after removing all exceptional primes and both tails -/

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
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime C c L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)

theorem late_log (ht : 32 ≤ t) : 1 ≤ log (2+t) ∧ log (2+t) ≤ 4*√t := by
  have ht' : 0 < t := by linarith
  have he : 0 < 2+t := by linarith
  have hs : √(2+t) ≤ 2*√t := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt ht'.le]; linarith
  have h₀ := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : 2^2 ≤ 2+t)
  rw [log_pow] at h₀
  have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h₀ hh
  refine ⟨by linarith,?_⟩
  linarith [log_sqrt he.le,log_le_sub_one_of_pos (sqrt_pos_of_pos he)]

include H h hf hd ha hr hl ht hz hu in
theorem available_mass (i : ι) :
    t ≤ (∑ p ∈ band L t u₀, commonPart P s p i) +
      deficit ι C A B F * log (2+t) := by
  have h₀ : 1 ≤ t := by linarith
  have h₁ := (late_log ht).1
  have h₂ : 1 ≤ L := by linarith [log_le_sub_one_of_pos h.length]
  have hc := H.pos
  have hb := hf.base
  have hp := hf.approx (one_lt_exp_iff.mpr h.length) h₀ hz
  have hh : t ≤ (modelRate (P i) (exp L) B t:ℝ) + F := by
    have := le_mul_of_one_le_left (zero_le_one.trans h₀) (hp.slope i)
    linarith [(abs_le.mp (hp.close i)).1]
  have hw := H.summed_part (T := band L t u₀) (fun _ hx ↦ (mem_band.mp hx).1) hd i
  have he := bad_above_cutoff (T := band L t u₀) hd.1 hl h.length hr (zero_le_one.trans h₀)
    hz (fun _ hx ↦ (mem_band.mp hx).1) (fun _ hx ↦ (mem_band.mp hx).2.1)
  have hs : 200*log (2+t) + 2*A/L ≤ (200+2*A)*log (2+t) := by
    linarith [div_le_self (by positivity : 0 ≤ 2*A) h₂,mul_le_mul_of_nonneg_left h₁ ha]
  have hi := mul_le_mul_of_nonneg_left (he.trans hs) hc
  have hv := mul_le_mul_of_nonneg_left (log_square h₀ h.size hu)
    (show 0 ≤ C*(8*B+12) by nlinarith)
  have hd' : 0 ≤ F + 2*primeLoss ι C := by have := hf.pos; unfold primeLoss; positivity
  unfold deficit
  linarith only [hh,H.band_intensity h hb t i,hw,hi,hv,mul_le_mul_of_nonneg_left h₁ hd']

def onset (ι : Type*) [Fintype ι] (C A B F : ℝ) :=
  max 32 ((8 * deficit ι C A B F)^2)

include H h hf hd ha hr hl hz hu in
theorem available_half (h₀ : onset ι C A B F ≤ t) (i : ι) :
    t/2 ≤ ∑ p ∈ band L t u₀, commonPart P s p i := by
  obtain ⟨ht,hd'⟩ := max_le_iff.mp h₀
  have hs := le_sqrt_of_sq_le hd'
  have hc := deficit_nonneg ι H.pos ha hf.base hf.pos
  linarith only [available_mass H h hf hd ha hr hl ht hz hu i,
    mul_le_mul_of_nonneg_left (late_log ht).2 hc,
    mul_le_mul_of_nonneg_right hs (sqrt_nonneg t),sq_sqrt (by linarith : 0 ≤ t)]

end
end
end PolynomialVisits.Valuations
