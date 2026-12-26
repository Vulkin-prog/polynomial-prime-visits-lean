module

public import PolynomialVisits.ParityMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential decay of the parity model away from every odd multiple of π -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable (h : Carries E Z W f σ S)
variable {θ η : ℝ} (hη : 0 < η) (hb : 1 ≤ b)

def Away (η θ : ℝ) := ∀ n : ℤ, η ≤ |θ - (π + n * (2*π))|

theorem multiplier_sq (θ : ℝ) : ‖1 + wave θ‖^2 = 2 * (1 + cos θ) := by
  have he : wave π = -1 := by rw [wave,mul_comm,Complex.exp_pi_mul_I]
  have hh := chord_sq (θ + π)
  rw [chord,wave_add,he,mul_neg_one,show -wave θ - 1 = -(1+wave θ) by ring,norm_neg,
    cos_add_pi,sub_neg_eq_add] at hh
  exact hh

theorem Away.multiplier (ha : Away η θ) : η ≤ π * ‖1 + wave θ‖ := by
  let n := round ((θ-π)/(2*π))
  let v := θ - (π + n*(2*π))
  have hv : |v| ≤ π := by
    have he : v = ((θ-π)/(2*π)-n)*(2*π) := by
      unfold v
      field_simp
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    have hh := mul_le_mul_of_nonneg_right (abs_sub_round ((θ-π)/(2*π))) (by positivity : 0 ≤ 2*π)
    exact hh.trans (by linarith)
  have hc : chord v = ‖1 + wave θ‖ := by
    have he := cos_add_int_mul_two_pi v n
    rw [show v + n*(2*π) = θ-π by unfold v; ring,cos_sub_pi] at he
    have hh : chord v ^ 2 = ‖1 + wave θ‖^2 := by rw [chord_sq,multiplier_sq,←he,sub_neg_eq_add]
    nlinarith [chord_nn v,norm_nonneg (1 + wave θ)]
  exact (ha n).trans ((abs_le_chord hv).trans_eq (congrArg (π * ·) hc))

include hb hη in
theorem Away.decay (ha : Away η θ) (j : ℕ) :
    ‖Complex.exp (-((b*j:ℝ):ℂ) * (1+wave θ))‖^2 ≤
      exp (-(η/π)^2 * j) := by
  rw [Complex.norm_exp,sq,←exp_add,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
    Complex.add_re,Complex.one_re,wave_real]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ η/π)
    ((div_le_iff₀' pi_pos).mpr ha.multiplier) 2
  rw [multiplier_sq] at he
  have hh : 0 ≤ 1 + cos θ := by linarith [neg_one_le_cos θ]
  apply exp_le_exp.mpr
  have hw := he.trans (le_mul_of_one_le_left (by positivity) hb)
  linarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) j)]

theorem decay_sum {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∑ j ∈ Icc 1 n, exp (-w * j) ≤ 1/w := by
  let F (i : ℕ) := exp (-w*i)
  have hh (i : ℕ) : w * F (i+1) ≤ F i - F (i+1) := by
    have he : exp w * F (i+1) = F i := by
      unfold F
      rw [←exp_add,Nat.cast_succ,show w + -w*((i:ℝ)+1) = -w*i by ring]
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp w) (show 0 ≤ F (i+1) from (exp_pos _).le)]
  have he : ∑ j ∈ Icc 1 n, exp (-w * j) = ∑ i ∈ range n, F (i+1) := by
    refine sum_bij' (fun j _ ↦ j-1) (fun i _ ↦ i+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_Icc,mem_range,F]; intros; try omega
    congr 3
    omega
  rw [he,le_div_iff₀' hw,mul_sum]
  refine (sum_le_sum (fun i _ ↦ hh i)).trans ?_
  rw [sum_range_sub']
  exact sub_le_iff_le_add.mpr (by simp [F]; positivity)

include h hη hb in
theorem Carries.pointwise (hj : j ∈ S) (hf : ∀ a ∈ E, ‖f a‖ ≤ 1) (ha : Away η θ) :
    ‖signedMean E Z W σ j (phase θ)‖^2 ≤
      2 * ((π/η)^2 * variationNorm (firstDiff (discrepancy E Z b f j))^2 +
        exp (-(η/π)^2 * j)) := by
  let v := variationNorm (firstDiff (discrepancy E Z b f j))
  let p := Complex.exp (-((b*j:ℝ):ℂ) * (1+wave θ))
  have hv : 0 ≤ v := tsum_nonneg fun _ ↦ norm_nonneg _
  have he : ‖bandError E Z W f σ b j θ‖ ≤ π/η * v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm _ η]
    refine le_trans (mul_le_mul_of_nonneg_right ha.multiplier (norm_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.strong hj b θ) pi_pos.le
  have hh : ‖signedMean E Z W σ j (phase θ)‖ ≤ π/η*v + ‖p‖ := by
    have hi := norm_sub_le (signedMean E Z W σ j (phase θ) - complexMean E f * p)
      (-(complexMean E f * p))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hi
    refine hi.trans (add_le_add he ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mean_le hf)
  have dd : ‖p‖^2 ≤ _ := ha.decay hη hb j
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  change _ ≤ 2 * ((π/η)^2 * v^2 + _)
  rw [←mul_pow]
  nlinarith [sq_nonneg (π/η*v - ‖p‖)]

def bandPeak (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (j : ℕ) (η : ℝ) :=
  ⨆ θ, if Away η θ then ‖signedMean E Z W σ j (phase θ)‖^2 else 0

include h hη hb in
theorem Carries.band {n : ℕ} (hS : S = Icc 1 n) (hf : ∀ a ∈ E, ‖f a‖ ≤ 1)
    (hd : ∑ j ∈ S, variationNorm (firstDiff (discrepancy E Z b f j))^2 ≤ Q) :
    ∑ j ∈ S, bandPeak E Z W σ j η ≤ (2 * π^2 * (Q+1)) / η^2 := by
  have he := decay_sum (w := (η/π)^2) (by positivity) n
  rw [←hS] at he
  refine le_trans (sum_le_sum (fun j hj ↦ show bandPeak E Z W σ j η ≤
    2 * ((π/η)^2 * variationNorm (firstDiff (discrepancy E Z b f j))^2 +
      exp (-(η/π)^2 * j)) from ?_)) ?_
  · apply ciSup_le
    intro θ
    split
    · exact h.pointwise hη hb hj hf ‹Away η θ›
    positivity
  rw [←mul_sum,sum_add_distrib,←mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) he) (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact le_of_eq (by field_simp)

/-- Equation (band), for all positive widths with a single constant. -/
theorem parity_band {P : ℤ[X]} (hP : Regular P) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) → ∀ η : ℝ, 0 < η →
    ∑ j ∈ indices x, bandPeak (dyad x) (largeCount P x) W (smallSign P x) j η ≤ C / η^2 := by
  obtain ⟨Q,R,hc⟩ := dyadic_differences hP
  refine ⟨2 * π^2 * (Q+1),?_⟩
  filter_upwards [hc,eventual_value hP.ne] with x hc hn
  intro W hW η hη
  exact (carries hn W).band hη (hP.family.positive ()) rfl (full_bound P hW)
    (hc (full P W) (full_bound P hW)).2.1

end
end
end PolynomialVisits.Signs
