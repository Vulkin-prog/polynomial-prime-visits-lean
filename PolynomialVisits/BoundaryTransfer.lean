module

public import PolynomialVisits.BoundarySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided estimates and weighted boundary transfer for all finite sets -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Matching
open Filter Valuations Relative
open scoped Topology
variable {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : Ω → ℝ} {Y X : Ω → κ → ℤ} {D : Ω → ℝ} {k k' : κ → ℤ} {S : Finset (κ → ℤ)}
    {t d a U R C F W h : ℝ} {f : (κ → ℤ) → ℝ}

variable (A : PathBound μ X Y D U) (P : PointBound μ X Y D U R t d C k W)

omit [DecidableEq κ] [Fintype κ] in
theorem loss_quarter (hc : 0 ≤ C) (hd : 0 < d) :
    C * loss d (8*C/d) ≤ 1/4 := by
  let x := 8*C/d
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : 1/2 ≤ log (2+x) := by
    have hu := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at hu
    exact le_trans (by linarith : 1/2 ≤ log (2:ℝ)) (log_le_log (by norm_num) (by linarith))
  change C * exp (-(d*x*log (2+x))) ≤ _
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have he : d*x = 8*C := by unfold x; field_simp
  rw [he]
  nlinarith [add_one_le_exp (8*C*log (2+x))]

omit [DecidableEq κ] [Fintype κ] in
theorem Weight.sum_atoms (hw : Weight μ) (Y : Ω → κ → ℤ) (S : Finset (κ → ℤ)) :
    prob μ (fun z ↦ Y z ∈ S) = ∑ k ∈ S, prob μ (fun z ↦ Y z = k) := by
  induction S using Finset.induction_on with
  | empty => simp [prob,Matching.part]
  | @insert k S hk ih =>
    rw [hw.split _ (fun z ↦ Y z = k),sum_insert hk,←ih]
    congr 1
    · congr 1
      ext z
      simp only [mem_insert]
      tauto
    congr 1
    ext z
    by_cases hz : Y z = k <;> simp [hz,hk]

include P in
theorem PointBound.bracket (hc : 4*C ≤ √t) :
    3/4 * W ≤ prob μ (fun z ↦ Y z = k) ∧ prob μ (fun z ↦ Y z = k) ≤ 2*W := by
  have ht := zero_lt_one.trans_le P.time
  have he := (le_div_iff₀' (by positivity : 0 < √t)).mpr P.local_error
  have hh : C * W / √t ≤ W/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hc P.wt]
  have hu := abs_le.mp (he.trans hh)
  constructor <;> linarith [P.wt]

include A P in
theorem PointBound.ball (hc : 4*C ≤ √t) (ht : 8*C/d ≤ t^2) :
    W ≤ 2 * prob μ (fun z ↦ X z - k ∈ shiftBox κ (U*(8*C/d))) := by
  let x := 8*C/d
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) P.size) P.rate.le
  have he : prob μ (fun z ↦ Y z = k ∧ x ≤ D z) ≤ 1/4 * W := by
    refine (P.tight x hx ht).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (loss_quarter P.size P.rate) P.wt
  have hh := A.wt.union_le (E := fun z ↦ Y z = k)
    (H := fun z ↦ X z - k ∈ shiftBox κ (U*x)) (K := fun z ↦ Y z = k ∧ x ≤ D z)
  have hj : prob μ (fun z ↦ Y z = k) ≤ prob μ (fun z ↦ X z - k ∈ shiftBox κ (U*x)) +
      prob μ (fun z ↦ Y z = k ∧ x ≤ D z) := by
    apply hh
    intro z hz
    rcases le_total x (D z) with hm|hm
    · exact .inr ⟨hz,hm⟩
    left
    rw [←hz]
    exact mem_shiftBox fun i ↦ (A.gap z i).trans (mul_le_mul_of_nonneg_left hm A.cost)
  change W ≤ 2 * prob μ (fun z ↦ X z - k ∈ shiftBox κ (U*x))
  linarith [(P.bracket hc).1]

include A in
theorem PathBound.boundary (ht : 0 < t)
    (hs : ∀ k ∈ S, PointBound μ X Y D U R t d C k (f k)) :
    |prob μ (fun z ↦ X z ∈ S) - ∑ k ∈ S, f k| ≤
      C / √t * (∑ k ∈ S, f k) + edgePrice κ U R d C * ∑ k ∈ edge S, f k := by
  refine (abs_sub_le _ (prob μ (fun z ↦ Y z ∈ S)) _).trans ?_
  rw [add_comm (C / _ * _),mul_sum,mul_sum]
  refine add_le_add ((A.cross S).trans (sum_le_sum
    fun k hk ↦ (hs k (mem_filter.mp hk).1).incidence A)) ?_
  rw [A.wt.sum_atoms,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk ↦ ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact (hs k hk).local_error

end Matching

end
end
end PolynomialVisits
