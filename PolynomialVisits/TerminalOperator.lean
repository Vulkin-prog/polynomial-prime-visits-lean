module

public import PolynomialVisits.RecordPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer to the preceding letter and the weight of opening a new block -/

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

theorem follow_terminal (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1) (hh : Probe h H) (hl : Terminal L B) (a : ι) :
    Terminal (follow D h L a) (H*B) := by
  refine ⟨mul_nonneg hh.size hl.size,fun b ↦ ?_,fun b u hu ↦ ?_⟩
  · exact ((measurable_id.mul measurable_const).mul (hh.measurable a)).mul (hl.measurable a)
  · have he := hh.range a u (Set.Ioo_subset_Icc_self hu)
    have hu' := (mul_le_of_le_one_left (hd b a).1 hu.2.le).trans (hd b a).2
    rw [follow,norm_mul,norm_mul,Real.norm_of_nonneg (mul_nonneg hu.1.le (hd b a).1),
      Real.norm_of_nonneg he.1]
    exact mul_le_mul ((mul_le_of_le_one_left he.1 hu').trans he.2)
      (hl.range _ _ hu) (norm_nonneg _) hh.size

theorem bonus_meas (c : ι → ℝ) (hh : Probe h H) (hl : Terminal L B) (a : ι) :
    Measurable (bonus c h L a) :=
  (measurable_const.mul (hh.measurable a)).mul (hl.measurable a)

theorem bonus_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H) (hl : Terminal L B)
    (a : ι) (hu : u ∈ Set.Ioo (0:ℝ) 1) : ‖bonus c h L a u‖ ≤ H*B := by
  have he := hh.range a u (Set.Ioo_subset_Icc_self hu)
  rw [bonus,norm_mul,norm_mul,Real.norm_of_nonneg (hc a).1,Real.norm_of_nonneg he.1]
  exact mul_le_mul ((mul_le_of_le_one_left he.1 (hc a).2).trans he.2)
    (hl.range _ _ hu) (norm_nonneg _) hh.size

theorem fresh_term (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ)
    (hh : Probe h H) (hl : Terminal L B)
    (b : Fin q → ι) (a : ι) (ht : t ≤ 1) :
    IntegrableOn (fun u ↦ piece c D h b u * bonus c h L a u) (Set.Ioo 0 t) := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ((piece_meas c D hh b).mul (bonus_meas c hh hl a)).aestronglyMeasurable (H^q*(H*B)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le ht⟩
  rw [norm_mul]
  exact mul_le_mul (piece_bound hc D hh b (Set.Ioo_subset_Icc_self hu'))
    (bonus_bound hc hh hl a hu') (norm_nonneg _) (pow_nonneg hh.size _)

variable [Fintype ι]

def advance (D : ι → ι → ℝ) (h L : ι → ℝ → ℝ) (b : ι) (u : ℝ) :=
  ∑ a, follow D h L a b u

def opening (c : ι → ℝ) (h L : ι → ℝ → ℝ) (u : ℝ) :=
  ∑ a, bonus c h L a u

theorem advance_terminal (hd : ∀ a b, 0 ≤ D a b ∧ D a b ≤ 1) (hh : Probe h H) (hl : Terminal L B) :
    Terminal (advance D h L) (Fintype.card ι * H * B) := by
  refine ⟨mul_nonneg (mul_nonneg (by positivity) hh.size) hl.size,fun b ↦ ?_,fun b u hu ↦ ?_⟩
  · exact Finset.measurable_fun_sum _ fun a _ ↦ (follow_terminal hd hh hl a).measurable b
  · refine (norm_sum_le ..).trans ?_
    simpa [mul_assoc] using sum_le_card_nsmul univ _ (H*B)
      (fun a _ ↦ (follow_terminal hd hh hl a).range b u hu)

theorem opening_meas (c : ι → ℝ) (hh : Probe h H) (hl : Terminal L B) :
    Measurable (opening c h L) :=
  Finset.measurable_fun_sum _ fun a _ ↦ bonus_meas c hh hl a

theorem opening_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hh : Probe h H) (hl : Terminal L B)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) : ‖opening c h L u‖ ≤ Fintype.card ι * H * B := by
  refine (norm_sum_le ..).trans ?_
  simpa [mul_assoc] using sum_le_card_nsmul univ _ (H*B) (fun a _ ↦ bonus_bound hc hh hl a hu)

def coeffAt (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (q : ℕ) (t : ℝ) :=
  ∑ b : Fin q → ι, piece c D h b t

@[simp] theorem coeff_one (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (q : ℕ) :
    coeffAt c D h q 1 = recordCoeff c D h q := rfl

@[simp] theorem coeff_zero (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (t : ℝ) :
    coeffAt c D h 0 t = 1 := by
  simp [coeffAt,piece,recordWeight,measureReal_def,cube,volume_pi_pi]

theorem coeff_meas (c : ι → ℝ) (D : ι → ι → ℝ) (hh : Probe h H)
    (q : ℕ) : Measurable (coeffAt c D h q) :=
  Finset.measurable_fun_sum _ fun b _ ↦ piece_meas c D hh b

theorem coeffAt_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (q : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖coeffAt c D h q t‖ ≤ (Fintype.card ι * H)^q := by
  refine (norm_sum_le ..).trans ?_
  simpa [Fintype.card_fun,mul_pow] using sum_le_card_nsmul (univ : Finset (Fin q → ι))
    _ (H^q) (fun b _ ↦ piece_bound hc D hh b ht)

end Occupation

end
end
end PolynomialVisits
