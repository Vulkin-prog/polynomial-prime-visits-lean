module

public import PolynomialVisits.BlockTotals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first and second moments of a nonnegative test of the total masses -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval
variable {ι : Type*} [Fintype ι] {c v w : ι → ℝ} {D : ι → ι → ℝ} {a b : ι} {t : ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hd : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i)

def firstTerm (c v : ι → ℝ) := ∑ a, c a * v a
def crossTerm (c : ι → ℝ) (D : ι → ι → ℝ) (v w : ι → ℝ) :=
  ∑ a, c a * v a * ∑ b, D a b * w b

theorem total_opening (c v : ι → ℝ) (t : ℝ) :
    opening c (totalTest v) (fun _ _ ↦ 1) t = firstTerm c v := by
  simp [opening,bonus,totalTest,firstTerm]

theorem total_advance (c v : ι → ℝ) (D : ι → ι → ℝ) (t : ℝ) :
    opening c (totalTest v) (advance D (totalTest v) (fun _ _ ↦ 1)) t =
      crossTerm c D v v * t := by
  rw [opening,crossTerm,sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [bonus,totalTest,advance,follow,mul_one,mul_sum,sum_mul]
  exact sum_congr rfl fun b _ ↦ by ring

include hc hd hv in
theorem total_linear (ht : t ∈ Set.Icc (0:ℝ) 1) : coeffAt c D (totalTest v) 1 t = firstTerm c v * t := by
  rw [← ending_one _ _ _ 0,ending_step hc hd (Blocks.total_probe hv) (terminal_one _) _ ht.2]
  simp [ending,total_opening,Real.volume_real_Ioo,max_eq_left ht.1,mul_comm]

include hc hd hv in
theorem total_first : recordMoment c D (totalTest v) 1 = firstTerm c v := by
  rw [recordMoment,← coeff_one,total_linear hc hd hv ⟨zero_le_one,le_rfl⟩]
  simp

include hc hd hv in
theorem total_second :
    recordMoment c D (totalTest v) 2 = firstTerm c v ^ 2 + crossTerm c D v v := by
  have hh := Blocks.total_probe hv
  have he : (∫ u in Set.Ioo (0:ℝ) 1, coeffAt c D (totalTest v) 1 u *
      opening c (totalTest v) (fun _ _ ↦ 1) u) = firstTerm c v ^ 2 * (1/2) := by
    have hw : (∫ u in Set.Ioo (0:ℝ) 1, u) = 1/2 := by
      simpa [one_add_one_eq_two] using int_power (t := 1) zero_le_one 1
    rw [← hw,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [total_linear hc hd hv (Set.Ioo_subset_Icc_self hu),total_opening]
    ring
  have hu : (∫ u in Set.Ioo (0:ℝ) 1, u) = 1/2 := by simpa [one_add_one_eq_two] using int_power (t := 1) zero_le_one 1
  rw [recordMoment,← coeff_one,← ending_one _ _ _ 1,ending_step hc hd hh (terminal_one _) _ le_rfl,
    he,ending_step hc hd hh (advance_terminal hd hh (terminal_one _)) 0 le_rfl]
  simp only [ending,coeff_zero,one_mul,total_advance]
  rw [integral_const_mul (crossTerm c D v v) (fun u ↦ u),hu]
  norm_num [Nat.factorial]
  ring

theorem cross_expand (c v w : ι → ℝ) (D : ι → ι → ℝ) :
    crossTerm c D (v+w) (v+w) =
      (crossTerm c D v v + crossTerm c D v w) + (crossTerm c D w v + crossTerm c D w w) := by
  simp only [crossTerm,Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  ring

variable [DecidableEq ι]

def coord (a i : ι) := if i = a then (1:ℝ) else 0

omit [Fintype ι] in
theorem coord_nonneg (a i : ι) : 0 ≤ coord a i := by
  unfold coord
  split <;> simp

theorem cross_coord (c : ι → ℝ) (D : ι → ι → ℝ) (a b : ι) :
    crossTerm c D (coord a) (coord b) = c a * D a b := by
  simp [crossTerm,coord,mul_ite,ite_mul]

theorem first_coord (c : ι → ℝ) (a : ι) : firstTerm c (coord a) = c a := by
  simp [firstTerm,coord,mul_ite]

end Occupation

end
end
end PolynomialVisits
