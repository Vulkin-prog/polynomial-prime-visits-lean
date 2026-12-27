module

public import PolynomialVisits.ResolventBox
public import PolynomialVisits.TerminalOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluating the matrix family against a time dependent probe -/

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

def Probe.input (hh : Probe h H) (u : ℝ) (a : ι) : Set.Icc (0:ℝ) H :=
  ⟨(Set.Ioo (0:ℝ) 1).indicator (fun t ↦ t * h a t) u, by
    by_cases hu : u ∈ Set.Ioo (0:ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have he := hh.range a u (Set.Ioo_subset_Icc_self hu)
      exact ⟨mul_nonneg hu.1.le he.1,(mul_le_of_le_one_left he.1 hu.2.le).trans he.2⟩
    · rw [Set.indicator_of_notMem hu]
      exact ⟨le_rfl,hh.size⟩⟩

omit [Fintype ι] in
theorem Probe.input_measurable (hh : Probe h H) : Measurable hh.input :=
  Measurable.of_eval fun a ↦
    ((measurable_id.mul (hh.measurable a)).indicator measurableSet_Ioo).subtype_mk

omit [Fintype ι] in
theorem Probe.input_val (hh : Probe h H) (a : ι) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    (hh.input u a : ℝ) = u * h a u := Set.indicator_of_mem hu (fun t ↦ t * h a t)

def reading (hh : Probe h H) (F : BoxMat ι H) (a : ι) (u : ℝ) :=
  ∑ b, F a b (hh.input u)

theorem reading_terminal (F : BoxMat ι H) :
    Terminal (reading hh F) (Fintype.card ι * ‖F‖) := by
  refine ⟨by positivity,fun a ↦ ?_,fun a u _ ↦ ?_⟩
  · exact Finset.measurable_fun_sum _ fun b _ ↦
      (F a b).continuous.measurable.comp hh.input_measurable
  · refine (norm_sum_le ..).trans ?_
    have hb (b : ι) : ‖F a b (hh.input u)‖ ≤ ‖F‖ :=
      ((F a b).norm_coe_le_norm _).trans (Matrix.norm_apply_le_linfty_opNorm F a b)
    simpa using sum_le_card_nsmul univ _ ‖F‖ (fun b _ ↦ hb b)

include hc in
theorem opening_reading (F : BoxMat ι H) :
    IntegrableOn (opening c h (reading hh F)) (Set.Ioo 0 1) := by
  refine IntegrableOn.of_bound (by simp)
    (opening_meas c hh (reading_terminal hh F)).aestronglyMeasurable
      (Fintype.card ι * H * (Fintype.card ι * ‖F‖)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact opening_bound hc hh (reading_terminal hh F) hu

def integrated (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H) : BoxMat ι H →ₗ[ℝ] ℝ where
  toFun F := ∫ u in Set.Ioo 0 1, opening c h (reading hh F) u
  map_add' F G := by
    simp only [← integral_add (opening_reading hc hh F) (opening_reading hc hh G)]
    apply integral_congr_ae
    filter_upwards with u
    simp [opening,bonus,reading,sum_add_distrib,mul_add]
  map_smul' t F := by
    simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [opening,bonus,reading,Matrix.smul_apply,smul_apply,smul_eq_mul,
      ← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ mul_left_comm ..

def integrateBox (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H) : BoxMat ι H →L[ℝ] ℝ :=
  (integrated hc hh).mkContinuous (Fintype.card ι * H * Fintype.card ι) fun F ↦ by
    have hb := norm_setIntegral_le_of_norm_le_const
      (by simp : volume (Set.Ioo (0:ℝ) 1) < ⊤)
      (fun _ hu ↦ opening_bound hc hh (reading_terminal hh F) hu)
    change ‖∫ u in Set.Ioo 0 1, opening c h (reading hh F) u‖ ≤ _
    simpa only [Real.volume_real_Ioo,sub_zero,max_eq_left zero_le_one,mul_one,mul_assoc] using hb

end Occupation

end
end
end PolynomialVisits
