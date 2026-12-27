module

public import PolynomialVisits.RadiusChoice
public import PolynomialVisits.SieveTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dyadic radius for both bounded lattice shifts and coupling failures -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

open Relative
variable {U γ P : ℝ} (hn : 1 ≤ n) (hu : 1 ≤ U) (hg : 0 < γ)

def surcharge (U : ℝ) := 1 + log (2*U) / log 2

def scale (U γ : ℝ) (b : ℤ) := 1 + (b:ℝ)^2 + U*surcharge U/(γ*log 2)

def cutoff (U P : ℝ) (n : ℕ) := (2:ℝ)^depth P n / U

include hu in
theorem surcharge_one : 1 ≤ surcharge U := by
  have ha := log_nonneg (show 1 ≤ 2*U by linarith)
  have he := log_pos (show (1:ℝ) < 2 by norm_num)
  exact le_add_of_nonneg_right (by positivity)

include hu hg in
theorem scale_one (b : ℤ) : 1 ≤ scale U γ b ∧ (b:ℝ)^2 ≤ scale U γ b ∧
    U*surcharge U / (γ*log 2) ≤ scale U γ b := by
  have h := zero_lt_one.trans_le (surcharge_one hu)
  have he := log_pos (show (1:ℝ) < 2 by norm_num)
  have hs := zero_lt_one.trans_le hu
  have ha : 0 < U*surcharge U / (γ*log 2) := by positivity
  unfold scale;constructor <;> [skip;constructor] <;> nlinarith [sq_nonneg (b:ℝ)]

include hu hg hn in
theorem radius_shift (b : ℤ) : |(b:ℝ)| ≤ 2^depth (scale U γ b) n := by
  have h := scale_one hu hg b
  apply le_of_sq_le_sq _ (by positivity)
  have hh := depth_ge (scale U γ b) n
  rw [sq_abs]
  exact ((h.2.1.trans (le_mul_of_one_le_right (zero_le_one.trans h.1) (ell_one hn))).trans
    hh).trans (by rw [sq];exact mul_le_mul_of_nonneg_right (depth_size _) (by positivity))

include hu in
theorem log_cost (p : ℕ) :
    (p+1:ℝ)*log 2 ≤ surcharge U * log (2 + 2^p / U) := by
  have hs := zero_lt_one.trans_le hu
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  have he := log_nonneg (show 1 ≤ 2*U by linarith)
  have ha := log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 2+2^p/U from le_add_of_nonneg_right (by positivity))
  have hb := mul_le_mul_of_nonneg_left ha (div_nonneg he ht.le)
  rw [div_mul_cancel₀ _ ht.ne'] at hb
  have hh := log_le_log (show 0 < (2:ℝ)^p*2 by positivity)
    (show (2:ℝ)^p*2 ≤ 2*U*(2+2^p/U) by
      rw [mul_add,mul_assoc 2 U (_ / U), mul_div_cancel₀ _ hs.ne'];nlinarith)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)] at hh
  unfold surcharge;linarith

include hn hu hg in
theorem cutoff_tail (b : ℤ) : loss γ (cutoff U (scale U γ b) n) ≤ (n:ℝ)⁻¹ := by
  let P := scale U γ b
  let p := depth P n
  have ha := zero_lt_one.trans_le (surcharge_one hu)
  have he := log_pos (show (1:ℝ) < 2 by norm_num)
  have hs := zero_lt_one.trans_le hu
  have ho := zero_lt_one.trans_le (ell_one hn)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : U*surcharge U ≤ P * (γ*log 2) :=
    (div_le_iff₀ (by positivity)).mp (scale_one hu hg b).2.2
  have h₁ := mul_le_mul_of_nonneg_right h₀ ho.le
  have h₂ := mul_le_mul_of_nonneg_right (depth_ge P n) (show 0 ≤ γ*log 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (log_cost hu p) (show 0 ≤ γ*2^p by positivity)
  have hf : exp (-log n) = (n:ℝ)⁻¹ := by rw [exp_neg,exp_log hn']
  rw [loss,←hf,exp_le_exp,neg_le_neg_iff]
  refine le_trans (le_add_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num)) ?_
  change ell n ≤ γ * (2^p/U) * log (2+2^p/U)
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ ha
  change P*ell n*(γ*log 2) ≤ ((p:ℝ)+1)*2^p*(γ*log 2) at h₂
  linarith only [h₁,h₂,h₃]

include hn hu in
theorem cutoff_length (hp : 1 ≤ P) (ht : 8*P ≤ T) (ht' : (n:ℝ) ≤ T) :
    0 < cutoff U P n ∧ cutoff U P n ≤ T^2 := by
  have hs := zero_lt_one.trans_le hu
  have hh : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have ha : √n ≤ T := (show √n ≤ (n:ℝ) by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),one_le_sqrt.mpr hh]).trans ht'
  have hu' := zero_lt_one.trans_le hp
  have he : 0 ≤ T := zero_le_one.trans (hh.trans ht')
  refine ⟨by unfold cutoff; positivity,(div_le_self (by positivity) hu).trans ?_⟩
  refine (power_le hn hp).trans ?_
  have h := mul_le_mul_of_nonneg_left (ell_sqrt hn) (show 0 ≤ 4*P by positivity)
  exact h.trans (by nlinarith [mul_le_mul ht ha (sqrt_nonneg _) he])

end Short

end
end
end PolynomialVisits
