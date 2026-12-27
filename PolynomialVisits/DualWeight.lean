module

public import PolynomialVisits.SimplexLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Any divergent multiplier has vanishing normalized dual cost -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter
open scoped Topology
variable {d j T : ℕ} {a B δ ε : ℝ} {v : ℕ → ℝ} {E : ℕ → ℂ}

def dualCost (d : ℕ) (v : ℕ → ℝ) (T : ℕ) :=
  ∑ j ∈ Icc 1 T, 1 / atomScale d j * (v j)⁻¹

def energy (d : ℕ) (v : ℕ → ℝ) (E : ℕ → ℂ) (T : ℕ) :=
  ∑ j ∈ Icc 1 T, v j * visitWeight d j * ‖E j‖^2

theorem dual_small (hd : d = 1 ∨ d = 2)
    (hp : ∀ j, 0 < j → 0 < v j) (hv : Tendsto v atTop atTop)
    (he : 0 < ε) : ∀ᶠ T in atTop, dualCost d v T < ε * visitMass d T := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hv.inv_tendsto_atTop.eventually (gt_mem_nhds (half_pos he)))
  have ht := (mass_top hd).const_mul_atTop (half_pos he)
  filter_upwards [ht.eventually (eventually_gt_atTop (dualCost d v N))] with T hT
  let f (j : ℕ) := 1 / atomScale d j * (v j)⁻¹
  have hn (j : ℕ) (hj : 0 < j) : 0 ≤ f j :=
    mul_nonneg (div_nonneg zero_le_one (atomScale_nonneg ..)) (inv_nonneg.mpr (hp j hj).le)
  have hh : ∑ j ∈ Icc 1 T, (if j ≤ N then f j else 0) ≤ dualCost d v N := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ ↦ hn j (mem_Icc.mp hj).1)
    exact fun j hj ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  have hu : dualCost d v T ≤ dualCost d v N + ε/2 * visitMass d T := by
    rw [visitMass_eq,mul_sum]
    refine le_trans ?_ (add_le_add_left hh _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have h₀ := div_nonneg zero_le_one (atomScale_nonneg d j)
    split
    · exact le_add_of_nonneg_right (mul_nonneg (half_pos he).le h₀)
    · next hj' =>
      rw [zero_add,mul_comm (ε/2)]
      exact mul_le_mul_of_nonneg_left (hN j (le_of_not_ge hj')).le h₀
  linarith

theorem energy_nonneg (hp : ∀ j, 0 < j → 0 < v j)
    (d : ℕ) (E : ℕ → ℂ) (T : ℕ) : 0 ≤ energy d v E T :=
  sum_nonneg fun _ hj ↦ mul_nonneg (mul_nonneg (hp _ (mem_Icc.mp hj).1).le
    (visitWeight_nonneg ..)) (sq_nonneg _)

theorem weighted_cauchy (hp : ∀ j, 0 < j → 0 < v j)
    (d : ℕ) (E : ℕ → ℂ) (T : ℕ) :
    (∑ j ∈ Icc 1 T, (1 / atomScale d j) * ‖E j‖)^2 ≤
      energy d v E T * (dualCost d v T * visitMass d T) := by
  let f j := v j * visitWeight d j
  let g j := (1 / atomScale d j) * (v j)⁻¹ * visitMass d j
  have hf (j : ℕ) (hj : 0 < j) : 0 < f j :=
    mul_pos (hp j hj) (by
      have h := visitMass_pos d hj
      have h' := scale_pos_time (d := d) hj
      unfold visitWeight
      positivity)
  have hg (j : ℕ) (hj : 0 < j) : 0 ≤ g j :=
    mul_nonneg (mul_nonneg (div_nonneg zero_le_one (atomScale_nonneg ..))
      (inv_nonneg.mpr (hp _ hj).le)) (visitMass_nonneg ..)
  have he (j : ℕ) (hj : 0 < j) :
      1 / atomScale d j * ‖E j‖ = √(f j) * ‖E j‖ * √(g j) := by
    rw [mul_right_comm _ ‖E j‖,← Real.sqrt_mul (hf j hj).le]
    have hx : f j * g j = (1 / atomScale d j)^2 := by
      have ha := hp j hj
      have hb := visitMass_pos d hj
      have hc := scale_pos_time (d := d) hj
      unfold f g visitWeight
      field_simp
    rw [hx,sqrt_sq (div_nonneg zero_le_one (atomScale_nonneg ..))]
  rw [sum_congr rfl fun j hj ↦ he j (mem_Icc.mp hj).1]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun j ↦ √(f j) * ‖E j‖)
    (fun j ↦ √(g j))).trans ?_
  have h₁ : ∑ j ∈ Icc 1 T, (√(f j) * ‖E j‖)^2 = energy d v E T := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mul_pow,sq_sqrt (hf j (mem_Icc.mp hj).1).le]
  rw [h₁,dualCost,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) (energy_nonneg hp ..)
  obtain ⟨hl,hh⟩ := mem_Icc.mp hj
  rw [sq_sqrt (hg _ hl)]
  exact mul_le_mul_of_nonneg_left (visitMass_mono d hh)
    (mul_nonneg (div_nonneg zero_le_one (atomScale_nonneg ..)) (inv_nonneg.mpr (hp _ hl).le))

theorem energy_large (hd : d = 1 ∨ d = 2)
    (hp : ∀ j, 0 < j → 0 < v j) (hv : Tendsto v atTop atTop)
    (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ T in atTop, ∀ E : ℕ → ℂ,
      δ * visitMass d T ≤ ‖∑ j ∈ Icc 1 T, ((1 / atomScale d j:ℝ):ℂ) * E j‖ →
      B < energy d v E T := by
  let A := |B|+1
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [dual_small hd hp hv (show 0 < δ^2/A by positivity),
    eventually_gt_atTop 0] with T ht hT
  intro E he
  have hJ := visitMass_pos d hT
  have hu : δ * visitMass d T ≤ ∑ j ∈ Icc 1 T, (1 / atomScale d j) * ‖E j‖ := by
    refine he.trans ((norm_sum_le ..).trans (sum_le_sum fun j _ ↦ ?_))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (div_nonneg zero_le_one (atomScale_nonneg ..))]
  have hh := (pow_le_pow_left₀ (mul_nonneg hδ.le hJ.le) hu 2).trans (weighted_cauchy hp d E T)
  have hc : 0 ≤ dualCost d v T := sum_nonneg fun _ hj ↦
    mul_nonneg (div_nonneg zero_le_one (atomScale_nonneg ..))
      (inv_nonneg.mpr (hp _ (mem_Icc.mp hj).1).le)
  by_contra! h
  have ha' : energy d v E T ≤ A := h.trans ((le_abs_self B).trans (by unfold A; linarith))
  have hl := hh.trans (mul_le_mul_of_nonneg_right ha' (mul_nonneg hc hJ.le))
  have hb := hl.trans_lt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht hJ) ha)
  have heq : A * (δ^2/A * visitMass d T * visitMass d T) = (δ * visitMass d T)^2 := by
    field_simp
  exact (lt_irrefl _ (hb.trans_eq heq))

end Occupation

end
end
end PolynomialVisits
