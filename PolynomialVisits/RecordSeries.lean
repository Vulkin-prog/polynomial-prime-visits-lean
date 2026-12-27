module

public import PolynomialVisits.RecordRecursion
public import PolynomialVisits.Volterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence and integration of the generating series near the origin -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q : ℕ} {ι : Type*} {x : Fin q → ℝ} {u t : ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι} {a : ι}
    {h L : ι → ℝ → ℝ} {H B : ℝ}
variable [Fintype ι]
variable {z : ℝ} (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1)
    (hh : Probe h H) (hl : Terminal L B) (hz : ‖z‖ * (Fintype.card ι * H) < 1)

def generating (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z t : ℝ) :=
  ∑' q, z^q * coeffAt c D h q t

include hc hh in
theorem coeff_power_bound (D : ι → ι → ℝ) (z : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    ‖z^q * coeffAt c D h q t‖ ≤ (‖z‖ * (Fintype.card ι * H)) ^ q := by
  rw [norm_mul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (coeffAt_bound hc D hh q ht) (by positivity)

include hc hh hz in
theorem generating_sum (D : ι → ι → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun q ↦ z^q * coeffAt c D h q t) (generating c D h z t) := by
  have hp := hh.size
  exact (Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hz)
    (coeff_power_bound hc hh D z ht)).hasSum

include hc hh hz in
theorem generating_bound (D : ι → ι → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖generating c D h z t‖ ≤ (1-‖z‖ * (Fintype.card ι * H))⁻¹ := by
  have hp := hh.size
  have he := hasSum_geometric_of_lt_one (by positivity) hz
  have hs := (generating_sum hc hh hz D ht).summable.norm
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (coeff_power_bound hc hh D z ht) he.summable).trans_eq he.tsum_eq)

include hh in
theorem generating_meas (c : ι → ℝ) (D : ι → ι → ℝ) (z : ℝ) :
    Measurable (generating c D h z) :=
  Measurable.tsum fun q ↦ measurable_const.mul (coeff_meas c D hh q)

include hc hh hl hz in
theorem ending_summable (D : ι → ι → ℝ) (ht : t ≤ 1) :
    Summable (fun q ↦ z^q * ending c D h L q t) := by
  have hp := hh.size
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hz).mul_right B) fun q ↦ ?_
  rw [norm_mul,norm_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ending_bound hc D hh hl q ht) (by positivity)

include hc hh hl hz in
theorem sum_opening (D : ι → ι → ℝ) (ht : t ≤ 1) :
    HasSum (fun q ↦ z^q * ∫ u in Set.Ioo 0 t, coeffAt c D h q u * opening c h L u)
      (∫ u in Set.Ioo 0 t, generating c D h z u * opening c h L u) := by
  have hp := hh.size
  have he := (summable_geometric_of_lt_one (by positivity) hz).mul_right (Fintype.card ι * H * B)
  simp_rw [← integral_const_mul,← mul_assoc]
  refine hasSum_integral_of_dominated_convergence
    (fun q _ ↦ (‖z‖*(Fintype.card ι * H))^q * (Fintype.card ι * H * B)) ?_ ?_
    (Eventually.of_forall fun _ ↦ he) (integrableOn_const (by simp [Real.volume_Ioo])) ?_
  · exact fun q ↦ ((measurable_const.mul (coeff_meas c D hh q)).mul
      (opening_meas c hh hl)).aestronglyMeasurable
  · intro q
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le ht⟩
    rw [norm_mul]
    exact mul_le_mul (coeff_power_bound hc hh D z (Set.Ioo_subset_Icc_self hu') q)
      (opening_bound hc hh hl hu') (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (generating_sum hc hh hz D ⟨hu.1.le,hu.2.le.trans ht⟩).mul_right _

end Occupation

end
end
end PolynomialVisits
