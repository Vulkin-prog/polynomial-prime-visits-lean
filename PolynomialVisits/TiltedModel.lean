module

public import PolynomialVisits.TiltedDefect
public import PolynomialVisits.ModelLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform local discrepancy tails under the tilted model, with the linear cost displayed -/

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

variable {v : ℕ → ι → ℕ} {x : ℝ}
variable {A H₀ D₀ F J : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (G : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι J A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold J (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*J*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)


variable (hI : Inside L t m θ R δ) (hj : C ≤ J)
  (hJ : tiltCost C R (ratioCap δ) ≤ 4*J) (hγ : 2 * rankin u₀ L ≤ δ)
variable (ht₀ : sieveThreshold J (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)
  (hδ : ∀ u : ℝ, 1 ≤ u → u ≤ t^2 → 2 * rankin u L ≤ δ)

include H hf hd ha hr hz h₀ hφ ht ht₀ hI hj hJ in
theorem Prescription.biased_model_peak (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        Valuations.level φ L t m z.2 = k) ≤ concentration l J C R δ := by
  have hL := H.regime.length
  have h32 := (max_le_iff.mp h₀).1
  have h₂ : t^2 ≤ sieveParam L M := le_trans (by nlinarith : t^2 ≤ 2*M^2)
    (time_room hL (zero_lt_one.trans_le H.scale.log_length) (h32.trans ht) hz)
  have h := H.larger_regime ht₀ h₂ hj
  rw [G.bias_second H.scale.roots hI (fun a ↦ Valuations.level φ L t m a = k)]
  exact biased_atoma H.scale.roots h hf hd ha hr H.scale.log_length
    (hz.trans (cutAt_anti (one_lt_exp_iff.mpr hL) ht)) (by nlinarith) h₀
    ((band_time hL ht).trans (band_subset hL.le hf.base h.size)) hφ G.prime hI hj hJ k

def tiltedFactor (l : κ → ι → ℤ) (J C R δ σ B : ℝ) :=
  tailFactor ι J σ B * concentration l J C R δ

omit [DecidableEq ι] [DecidableEq κ] in
theorem tiltedFactor_nonneg (l : κ → ι → ℤ) (J C R δ σ B : ℝ) :
    0 ≤ tiltedFactor l J C R δ σ B :=
  mul_nonneg (le_trans (by norm_num) (tailFactor_ge ..)) (concentration_nonneg ..)

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' hI hj hJ hδ in
theorem Prescription.biased_model_level (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z) ≤
      exp (switchCost C R B * x) * ((2*x+1)^Fintype.card ι *
        (tiltedFactor l J C R δ σ B * loss (tailRate ι σ B) x)) := by
  have hp := one_le_price ι hf.base
  have hp₀ := zero_lt_one.trans_le hp
  have hc := tailRate_pos ι H.scale.positive hf.base
  have ha' := concentration_nonneg l J C R δ
  have hf' := tailFactor_ge ι J σ B
  have hw : 1 ≤ (2*x+1)^Fintype.card ι := one_le_pow₀ (by linarith)
  have hs := switchCost_nonneg H.scale.roots.pos ((radius_pos θ).trans hI.size) hf.base
  have h32 := (max_le_iff.mp h₀).1
  by_cases hh : tailStart ι J σ B ≤ x
  · obtain ⟨h₁',h₂'⟩ := max_le_iff.mp hh
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp ((le_div_iff₀ hp₀).mpr h₂')
    have h₅ := div_le_self hx hp
    have h₆ := (h₅.trans hx').trans (by nlinarith : t^2 ≤ 2*M^2)
    have h₇ := h₆.trans (time_room H.regime.length
      (zero_lt_one.trans_le H.scale.log_length) (h32.trans ht) hz)
    have he := H.tilted_badlevel G hv hf hd ha hr hz
      ((h₅.trans hx').trans (by nlinarith : t^2 ≤ 2*t^2)) h₀ hφ ht h₃ h₇ h₄ hI hj hJ (hδ _ (H.larger_regime h₃ h₇ hj).size (h₅.trans hx')) k
    rw [mul_div_cancel₀ _ hp₀.ne'] at he
    refine he.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₅ hs)) ?_
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) ha'))
      (exp_pos _).le)
    refine mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith : 2*(x/price ι B)+1 ≤ 2*x+1) _) ?_
      (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) ha') (by positivity)
    rw [tiltedFactor,mul_right_comm (tailFactor ..)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hf'
      (loss_change (le_min H.regime.rate.le (by norm_num)) hp h₁')
      (exp_pos _).le (by linarith)) ha'
  refine (mul_le_mul_of_nonneg_left ((G.bias_weight H.scale.roots hI).mono (fun _ hz' ↦ hz'.1))
    (by positivity : 0 ≤ √t ^ Fintype.card κ)).trans
    ((H.biased_model_peak G hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ k).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (by positivity)
    (mul_nonneg (tiltedFactor_nonneg ..) (exp_pos _).le))
    (one_le_exp_iff.mpr (mul_nonneg hs hx)))
  refine le_trans ?_ (le_mul_of_one_le_left
    (mul_nonneg (tiltedFactor_nonneg ..) (exp_pos _).le) hw)
  rw [tiltedFactor,mul_right_comm]
  apply le_mul_of_one_le_left ha'
  have hl' (x) : 0 < loss (tailRate ι σ B) x := exp_pos _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (loss (tailRate ι σ B)
    (tailStart ι J σ B))⁻¹ ≤ tailFactor ι J σ B from le_add_of_nonneg_left (by norm_num))
      (hl' x).le)
  exact (inv_mul_cancel₀ (hl' _).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (loss_anti hc.le hx (le_of_not_ge hh))
      (inv_nonneg.mpr (hl' _).le))

end Valuations

end
end
end PolynomialVisits
