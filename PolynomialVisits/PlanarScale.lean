module

public import PolynomialVisits.UniformMoment
public import PolynomialVisits.GammaPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conversion between exact visit mass and logarithmic normalization -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}

theorem span_error (hn : 0 < n) :
    0 ≤ logSpan n - log (n:ℝ) ∧ logSpan n - log (n:ℝ) ≤ 1/n := by
  refine ⟨sub_nonneg.mpr (span_gt hn).le,?_⟩
  rw [logSpan,← log_div (by positivity) (by positivity)]
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

theorem span_close : Tendsto (fun n : ℕ ↦ logSpan n - log (n:ℝ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat
    ((eventually_gt_atTop 0).mono fun _ hn ↦ (span_error hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn ↦ (span_error hn).2)

theorem span_ratio : Tendsto (fun n : ℕ ↦ logSpan n / log (n:ℝ)) atTop (𝓝 1) := by
  have hh := span_close.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := hh.add_const 1
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  simp only [Function.comp_apply,sub_div,div_self hp.ne',sub_add_cancel]

theorem mass_line : Tendsto (fun n : ℕ ↦ visitMass 1 n / √(n:ℝ)) atTop (𝓝 2) := by
  simpa [duration] using mass_asymptotic (d := 1) (Or.inl rfl)

theorem mass_plane : Tendsto (fun n : ℕ ↦ visitMass 2 n / log (n:ℝ)) atTop (𝓝 1) := by
  have he := (mass_asymptotic (d := 2) (Or.inr rfl)).mul span_ratio
  simp only [content,duration,show ¬(2:ℕ) = 1 by decide,ite_false,one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_div_cancel₀ (span_pos hn).ne']

theorem line_main (a : ℝ) (q : ℕ) :
    returnMoment 1 a q * 2^q = mainMoment 1 a q := by
  rw [returnMoment,content_one,div_mul_cancel₀ _ (by positivity)]

theorem plane_main {a : ℝ} (ha : 0 < a) (q : ℕ) :
    returnMoment 2 a q * (1/a)^q = power expLaw q := by
  rw [exp_moment]
  simp [returnMoment,mainMoment,content,ha.ne']

end Occupation

end
end
end PolynomialVisits
