module

public import PolynomialVisits.RecordSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the last-letter recurrence against a resolvent -/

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

def Resolves (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (z : ℝ) (L : ι → ℝ → ℝ) :=
  ∀ a, ∀ u ∈ Set.Ioo (0:ℝ) 1, L a u = 1 + z * advance D h L a u

variable (hr : Resolves D h z L)

include hc hd hh hl hr in
theorem resolve_last (q : ℕ) (ht : t ≤ 1) :
    ending c D h L (q+1) t =
    coeffAt c D h (q+1) t + z * ending c D h (advance D h L) (q+1) t := by
  rw [ending,ending,coeffAt,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  have hi := last_integrable hc D hh (advance_terminal hd hh hl) b ht
  have he := (weight_integrable hc D hh b).mono_set (cube_sub ht)
  rw [piece,← integral_const_mul,← integral_add he (hi.const_mul _)]
  refine setIntegral_congr_fun (cube_meas _ t) fun x hx ↦ ?_
  rw [lastWeight,hr _ _ (summit_inside (cube_sub ht hx) _),lastWeight]
  ring

include hc hd hh hl hr in
theorem resolve_coeff (q : ℕ) (ht : t ≤ 1) :
    z^(q+1) * coeffAt c D h (q+1) t =
      z * (z^q * ∫ u in Set.Ioo 0 t, coeffAt c D h q u * opening c h L u) +
        z * (z^q * ending c D h (advance D h L) q t -
          z^(q+1) * ending c D h (advance D h L) (q+1) t) := by
  have he := (resolve_last hc hd hh hl hr q ht).symm.trans (ending_step hc hd hh hl q ht)
  rw [eq_sub_of_add_eq he]
  ring

include hc hd hh hl hr hz in
theorem series_equation (ht : t ∈ Set.Icc (0:ℝ) 1) :
    generating c D h z t =
      1 + ∫ u in Set.Ioo 0 t, generating c D h z u * (z * opening c h L u) := by
  have hs := (ending_summable hc hh (advance_terminal hd hh hl) hz D ht.2).hasSum
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  rw [sum_range_one,show ending c D h (advance D h L) 0 t = 0 from rfl,
    mul_zero,sub_zero] at hs'
  have hu := (hs.sub hs').mul_left z
  rw [sub_self,mul_zero] at hu
  have he := ((sum_opening hc hh hl hz D ht.2).mul_left z).add hu
  rw [add_zero] at he
  have hw := (hasSum_nat_add_iff' 1).mpr (generating_sum hc hh hz D ht)
  simp only [sum_range_one,coeff_zero,pow_zero,mul_one] at hw
  have hv := (hw.congr_fun (fun q ↦ (resolve_coeff hc hd hh hl hr q ht.2).symm)).unique he
  simp_rw [mul_left_comm (generating c D h z _) z,integral_const_mul]
  exact (sub_eq_iff_eq_add'.mp hv)

include hc hd hh hl hr hz in
theorem series_solution :
    generating c D h z 1 = exp (∫ u in Set.Ioo 0 1, z * opening c h L u) := by
  refine exponential_solution ?_ ?_ (fun _ ht ↦ series_equation hc hd hh hl hz hr ht)
  · refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      (measurable_const.mul (opening_meas c hh hl)).aestronglyMeasurable
      (‖z‖ * (Fintype.card ι * H * B)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (opening_bound hc hh hl hu) (norm_nonneg _)
  · refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      ((generating_meas hh c D z).mul
        (measurable_const.mul (opening_meas c hh hl))).aestronglyMeasurable
      ((1-‖z‖ * (Fintype.card ι * H))⁻¹ * (‖z‖ * (Fintype.card ι * H * B))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul,norm_mul]
    exact mul_le_mul (generating_bound hc hh hz D (Set.Ioo_subset_Icc_self hu))
      (mul_le_mul_of_nonneg_left (opening_bound hc hh hl hu) (norm_nonneg _))
      (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hz.le))

end Occupation

end
end
end PolynomialVisits
