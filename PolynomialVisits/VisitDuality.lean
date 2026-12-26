module

public import PolynomialVisits.LocalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing a weighted sum of visits by a single phase -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Finset ℕ} {W : ℕ → ℝ} {D : ℝ} {g : ℕ → Ω → ℂ}

def polarTest (z : ℂ) : ℂ := (‖z‖:ℂ)/z

theorem polar_norm (z : ℂ) : ‖polarTest z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [polarTest,hz]
  simp [polarTest,div_self (norm_ne_zero_iff.mpr hz)]

theorem polar_eval (z : ℂ) : polarTest z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

theorem cs_weighted (hW : ∀ j ∈ S, 0 < W j) (d c : ℕ → ℂ)
    (hc : ∑ j ∈ S, W j * ‖c j‖^2 ≤ D) :
    ‖∑ j ∈ S, d j * c j‖ ≤ √(∑ j ∈ S, ‖d j‖^2 / W j) * √D := by
  refine (norm_sum_le _ _).trans ?_
  have he (j) (hj : j ∈ S) :
      ‖d j * c j‖ = (‖d j‖/√(W j)) * (√(W j)*‖c j‖) := by
    rw [norm_mul,← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.2 (hW j hj)).ne']
  refine (sum_congr rfl he).le.trans ((sum_mul_le_sqrt_mul_sqrt S
    (fun j ↦ ‖d j‖ / √(W j)) (fun j ↦ √(W j) * ‖c j‖)).trans ?_)
  refine mul_le_mul (sqrt_le_sqrt (le_of_eq ?_)) (sqrt_le_sqrt
    (le_trans (le_of_eq ?_) hc)) (sqrt_nonneg _) (sqrt_nonneg _)
  · exact sum_congr rfl fun j hj ↦ by rw [div_pow,sq_sqrt (hW j hj).le]
  exact sum_congr rfl fun j hj ↦ by rw [mul_pow,sq_sqrt (hW j hj).le]

/-- The same test across all levels is sufficient to control every
linear combination in L¹. -/
theorem visit_duality (hW : ∀ j ∈ S, 0 < W j) (hm : ∀ j ∈ S, Measurable (g j))
    (hi : ∀ j ∈ S, Integrable (g j) μ)
    (h : ∀ F, UnitTest μ F →
      ∑ j ∈ S, W j * ‖∫ ω, F ω * g j ω ∂μ‖^2 ≤ D) (d : ℕ → ℂ) :
    (∫ ω, ‖∑ j ∈ S, d j * g j ω‖ ∂μ) ≤ √(∑ j ∈ S, ‖d j‖^2 / W j) * √D := by
  let f (ω) := ∑ j ∈ S, d j * g j ω
  let F (ω) := polarTest (f ω)
  have hf : Measurable f :=
    Finset.measurable_fun_sum S fun j hj ↦ measurable_const.mul (hm j hj)
  have hF : UnitTest μ F :=
    ⟨(hf.norm.complex_ofReal.div hf).aestronglyMeasurable,ae_of_all _ fun ω ↦ polar_norm _⟩
  have he : (↑(∫ ω, ‖f ω‖ ∂μ):ℂ) = ∑ j ∈ S, d j * ∫ ω, F ω * g j ω ∂μ := by
    rw [← integral_complex_ofReal]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum S (fun j hj ↦ ((hi j hj).bdd_mul hF.1 hF.2).const_mul (d j))]
    apply integral_congr_ae
    filter_upwards with ω
    rw [← polar_eval]
    change F ω * (∑ j ∈ S, d j * g j ω) = _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  have hh := cs_weighted hW d _ (h F hF)
  rw [← he,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ ↦ norm_nonneg _))] at hh
  exact hh

end
end
end PolynomialVisits
