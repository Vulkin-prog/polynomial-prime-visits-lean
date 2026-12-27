module

public import PolynomialVisits.LocalChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two positive masses shared by the exact wave and its normal approximation -/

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

def spike (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (i : ι) :=
  min (commonPart P s p i) (hitRate P p i:ℝ)

def floorRate (C R δ : ℝ) :=
  exp (-R) / (2 * (1 + shellCost C R (ratioCap δ)))

theorem floorRate_pos (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) : 0 < floorRate C R δ := by
  have := shellCost_nonneg hc (ratioCap_lt hδ) R
  unfold floorRate
  positivity

theorem floorRate_le (hc : 0 ≤ C) (hδ : 0 < δ) (R : ℝ) : floorRate C R δ ≤ exp (-R) := by
  have := shellCost_nonneg hc (ratioCap_lt hδ) R
  exact div_le_self (exp_pos _).le (by linarith)

theorem spike_nonneg (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ)
    (i : ι) : 0 ≤ spike P s p i :=
  le_min (commonPart_nonneg hp ..) (NNReal.coe_nonneg _)

include H hp₁ hd in
theorem RootLimit.spike_lower (i : ι) :
    (hitRate P p i:ℝ) ≤ spike P s p i + primeLoss ι C * blemish d p := by
  have hp := Nat.cast_nonneg (α := ℝ) p
  have hc : C ≤ primeLoss ι C := le_add_of_nonneg_right (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_right hc (div_nonneg (flag_bounds (p ∣ d)).1 hp)
  have hu := H.common_part hp₁ hd i
  rw [show (if p ∣ d then (p:ℝ)⁻¹ else 0) = flag (p ∣ d) / p by
    by_cases h : p ∣ d <;> simp [h,flag]] at hu
  rw [spike,←min_add_add_right]
  exact le_min (by unfold blemish; linarith)
    (le_add_of_nonneg_right (mul_nonneg (H.pos.trans hc) (blemish_nonneg ..)))

include H hp₁ h hot in
theorem Inside.site_pairs (s : ι → ℤ) (i : ι) :
    2*(floorRate C R δ * spike P s p i) ≤ localLaw P s L t m θ p 0 ∧
    2*(floorRate C R δ * spike P s p i) ≤ localLaw P s L t m θ p (firstHit i) := by
  let A := 1 + shellCost C R (ratioCap δ)
  have hs := shellCost_nonneg H.pos (ratioCap_lt h.slack) R
  have ha : 0 < A := by unfold A; positivity
  have hf := primeBias_bounds m h.size L t p
  have he : exp (logRatio L t m θ p) / p ≤ ratioCap δ := by
    simpa only [exp_zero,mul_one] using h.ratio hp₁
      (mul_nonneg h.slack.le (log_nonneg (by exact_mod_cast hp₁.pos : (1:ℝ) ≤ p)))
  have hz := hf.norm_pos H hp₁ s he (ratioCap_lt h.slack)
  have hu : normalization P s p (primeBias L t m θ p) ≤ A :=
    (hf.norm_upper H hp₁ s he (ratioCap_lt h.slack)).trans
      (add_le_add_right (div_le_self hs (by exact_mod_cast hp₁.pos)) _)
  have hb (u : ι → ℕ) (hm : spike P s p i ≤ exactMass P s p u)
      (hw : exp (-R) ≤ primeBias L t m θ p u) :
      2*(floorRate C R δ * spike P s p i) ≤ localLaw P s L t m θ p u := by
    have hh := spike_nonneg hp₁ P s i
    rw [localLaw,reweight,le_div_iff₀ hz]
    refine le_trans (mul_le_mul_of_nonneg_left hu
      (mul_nonneg zero_le_two (mul_nonneg (floorRate_pos H.pos h.slack R).le hh))) ?_
    rw [show 2 * (floorRate C R δ * spike P s p i) * A = spike P s p i * exp (-R) from by
      change 2 * (exp (-R) / (2*A) * spike P s p i) * A = _
      field_simp]
    exact mul_le_mul hm hw (exp_pos _).le (exact_nonneg hp₁ ..)
  constructor
  · apply hb _ ((min_le_left ..).trans (min_le_left ..))
    rw [hf.zero]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hf.size)
  apply hb _ ((min_le_left ..).trans (min_le_right ..))
  rw [primeBias,ite_eq_left hot,score_unit,exp_le_exp]
  exact (abs_le.mp ((coord_radius θ i).trans h.size)).1

include H hp₁ h hot in
theorem Inside.site_decay (s : ι → ℤ) (ξ : ι → ℝ) (i : ι) :
    ‖siteChar P s L t m θ p ξ‖ ≤
      exp (-(floorRate C R δ * (spike P s p i * (1 - cos (ξ i))))) := by
  obtain ⟨hw,hm⟩ := h.site H hp₁ s
  have he := (hw.char_hasSum (signal m p ξ)).norm
  refine le_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop ({0,firstHit i} : Finset (ι → ℕ))] with V hV
  have hf := h.site_pairs H hp₁ hot s i
  have hr := hw.sum.sum_le_tsum V (fun u _ ↦ hw.pos u)
  rw [hm.tsum_eq] at hr
  have hu := pair_decay (Z := score m p) (fun u _ ↦ hw.pos u) hr
    (hV (by simp : (0 : ι → ℕ) ∈ ({0,firstHit i} : Finset _)))
    (hV (by simp : firstHit i ∈ ({0,firstHit i} : Finset _)))
    (fun h' ↦ by simpa [firstHit] using congrFun h' i)
    (by funext j; simp [score,count])
    (mul_nonneg (floorRate_pos H.pos h.slack R).le (spike_nonneg hp₁ P s i))
    (by simpa only [mul_one] using hf.1) (by simpa only [mul_one] using hf.2) ξ
  rw [one_mul,score_unit,mul_assoc] at hu
  exact hu

include H hp₁ h in
theorem Inside.normal_decay (s : ι → ℤ) (ξ : ι → ℝ) (i : ι) :
    ‖siteNormal P s L t m θ p ξ‖ ≤
      exp (-(floorRate C R δ * (spike P s p i * (1 - cos (ξ i))))) := by
  rw [siteNormal,Complex.norm_exp,normal_real,exp_le_exp,neg_le_neg_iff]
  have hu : 1 - cos (ξ i) ≤ (ξ i)^2 / 2 := by
    have hh := pow_le_pow_left₀ (chord_nn _) (chord_le (ξ i)) 2
    rw [chord_sq,sq_abs] at hh
    linarith
  have he : floorRate C R δ ≤ exp (θ i) :=
    (floorRate_le H.pos h.slack R).trans (exp_le_exp.mpr
      (abs_le.mp ((coord_radius θ i).trans h.size)).1)
  have hn := sub_nonneg.mpr (cos_le_one (ξ i))
  have hm := mul_le_mul he (mul_le_mul (min_le_right (commonPart P s p i)
    (hitRate P p i:ℝ)) hu hn (NNReal.coe_nonneg _))
    (mul_nonneg (spike_nonneg hp₁ P s i) hn) (exp_pos _).le
  have hg : (hitRate P p i:ℝ) * (exp (θ i) * (ξ i)^2) ≤ proxy P p θ ξ 2 :=
    single_le_sum (f := fun j ↦ (hitRate P p j:ℝ) * (exp (θ j) * (ξ j)^2))
      (fun j _ ↦ mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (exp_pos _).le (sq_nonneg _)))
      (mem_univ i)
  unfold spike
  linarith only [hm,hg]

end Valuations

end
end
end PolynomialVisits
