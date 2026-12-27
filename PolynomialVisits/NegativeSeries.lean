module

public import PolynomialVisits.RecordSeries
public import PolynomialVisits.FourierBounds
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing positive laws by decaying exponentials and their finite Taylor sums -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ} {μ : Measure ℝ}
    {B z x : ℝ} {q : ℕ}

def decaying (z x : ℝ) := exp (z * |x|)

def laplace (μ : Measure ℝ) (z : ℝ) := ∫ x, decaying z x ∂μ

def laplacePoly (μ : Measure ℝ) (z : ℝ) (n : ℕ) :=
  ∑ q ∈ range n, (z^q / q.factorial) * absPower μ q

theorem decaying_norm (hz : z ≤ 0) (x : ℝ) : ‖decaying z x‖ ≤ 1 := by
  rw [decaying,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (abs_nonneg _))

theorem decaying_continuous (z : ℝ) : Continuous (decaying z) :=
  (continuous_const.mul continuous_id.abs).rexp

theorem decaying_integrable [IsFiniteMeasure μ] (hz : z ≤ 0) : Integrable (decaying z) μ :=
  Integrable.of_bound (decaying_continuous z).aestronglyMeasurable 1
    (Eventually.of_forall (decaying_norm hz))

theorem laplace_analytic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℝ (laplace μ) (Set.Iio 0) := by
  change AnalyticOnNhd ℝ (mgf (fun x : ℝ ↦ |x|) μ) _
  refine analyticOnNhd_mgf.mono (interior_maximal ?_ isOpen_Iio)
  exact fun t ht ↦ decaying_integrable (show t ≤ 0 from le_of_lt ht)

theorem laplace_tendsto {Q : ProbabilityMeasure ℝ} (h : Tendsto P l (𝓝 Q)) (hz : z ≤ 0) :
    Tendsto (fun u ↦ laplace (P u) z) l (𝓝 (laplace Q z)) :=
  ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le
    1 (decaying_continuous z) (decaying_norm hz) h

theorem exponential_approx (hz : z ≤ 0) (x : ℝ) (n : ℕ) :
    ‖decaying z x - ∑ q ∈ range n, z^q / q.factorial * |x|^q‖ ≤
      (2 * (4 * ‖z‖)^n / (n.factorial:ℝ)) * |x|^n := by
  have he : ‖Complex.exp ((z * |x|:ℝ):ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_exp,Complex.norm_real]
    exact decaying_norm hz _
  have hh := taylor_bound _ he n
  rw [← Complex.norm_real,Complex.ofReal_sub,decaying,Complex.ofReal_exp,Complex.ofReal_sum]
  have hp : (∑ q ∈ range n, ((z^q / q.factorial * |x|^q:ℝ):ℂ)) =
      taylor ((z * |x|:ℝ):ℂ) n := by
    refine sum_congr rfl fun q _ ↦ ?_
    push_cast
    rw [mul_pow]
    ring
  rw [hp]
  refine hh.trans_eq ?_
  rw [Complex.norm_real,norm_mul,Real.norm_of_nonneg (abs_nonneg _),← mul_assoc,mul_pow]
  ring

theorem laplace_error [IsFiniteMeasure μ] (hp : FinitePowers μ) (hz : z ≤ 0) (n : ℕ) :
    ‖laplace μ z - laplacePoly μ z n‖ ≤ (2 * (4 * ‖z‖)^n / (n.factorial:ℝ)) * absPower μ n := by
  have hi := fun (q : ℕ) (_ : q ∈ range n) ↦ (hp.abs q).const_mul (z^q / q.factorial)
  have hs := integrable_finsetSum _ hi
  rw [laplace,laplacePoly]
  simp_rw [absPower,← integral_const_mul]
  rw [← integral_finsetSum _ hi,← integral_sub (decaying_integrable hz) hs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    ((decaying_integrable hz).sub hs).norm ((hp.abs n).const_mul _) fun x ↦ exponential_approx hz x n)

end Occupation

end
end
end PolynomialVisits
