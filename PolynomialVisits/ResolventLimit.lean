module

public import PolynomialVisits.ResolventEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full Laplace functional, without restrictions on probe size -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology
variable {ι : Type*} [Fintype ι] {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ} {c v x : ι → ℝ}
variable (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H)
variable [DecidableEq ι] (hd : NonnegForm D) (hz : z ≤ 0)
variable {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ}

def exponentBox (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H) (D : ι → ι → ℝ) (z : ℝ) :=
  exp (z * integrateBox hc hh (boxInverse D H z))

include hd in
theorem exponentBox_analytic : AnalyticOnNhd ℝ (exponentBox hc hh D) (Set.Iio 0) := by
  intro s hs
  have he := ((integrateBox hc hh).analyticAt _).comp (inverse_analytic hd H s hs)
  exact (analyticAt_id.mul he).rexp

def transform (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) :=
  exp (-(∫ u in Set.Ioo 0 1, opening c h (response D h (-1)) u))

include hd in
theorem box_transform : exponentBox hc hh D (-1) = transform c D h := by
  rw [exponentBox,neg_one_mul,transform]
  congr 2
  change (∫ u in Set.Ioo 0 1, opening c h (reading hh (boxInverse D H (-1))) u) = _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [opening,bonus,reading_eq hh hd neg_one_lt_zero.le _ hu]

include hd hh hc in
theorem response_integrable :
    IntegrableOn (opening c h (response D h (-1))) (Set.Ioo 0 1) := by
  refine (opening_reading hc hh (boxInverse D H (-1))).congr_fun ?_ measurableSet_Ioo
  intro u hu
  simp only [opening,bonus,reading_eq hh hd neg_one_lt_zero.le _ hu]

include hd hh hc in
/-- Formula (laplace) for a positive semidefinite overlap and any bounded nonnegative
probe continuous almost everywhere. The finite moment limit is the only probabilistic input. -/
theorem transform_limit (hb : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hp : MomentArray l P (recordCoeff c D h)) :
    Tendsto (fun u ↦ laplace (P u) (-1)) l (𝓝 (transform c D h)) := by
  rw [← box_transform hc hh hd]
  refine laplace_all hc hb hh hp (exponentBox_analytic hc hh hd) ?_ neg_one_lt_zero
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he := (show z < 0 from hz).le
  refine ⟨_,_,reading_terminal hh (boxInverse D H z),reading_resolves hh hd he,?_⟩
  rw [integral_const_mul]
  rfl

end Occupation

end
end
end PolynomialVisits
