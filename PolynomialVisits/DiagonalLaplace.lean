module

public import PolynomialVisits.ScalarResolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Laplace limit of totals with distinct leading displacements -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} {c v : ι → ℝ} {a s t z u w : ℝ}
variable {h : ι → ℝ → ℝ} {H : ℝ} {α : Type*} {l : Filter α} {P : α → ProbabilityMeasure ℝ}

def separate (a b : ι) := if a = b then (1:ℝ) else 0
def diagonalSolution (h : ι → ℝ → ℝ) (z : ℝ) (a : ι) (u : ℝ) := resolvent1 z (h a u) u
def totalTest (v : ι → ℝ) (a : ι) (_ : ℝ) := v a

theorem separate_bound (a b : ι) : 0 ≤ separate a b ∧ separate a b ≤ 1 := by
  unfold separate
  split <;> simp

theorem separate_overlap {κ : Type*} {A : Finset ℝ} {p : ι → ℝ → κ → ℝ}
    (hA : Powers A) (hp : Function.Injective fun a ↦ p a (1/2)) :
    overlap A p = separate := by
  ext a b
  rw [overlap,separate]
  split
  next h => simp [h]
  next h => rw [hA.top_change (hp.ne (Ne.symm h))]; norm_num

theorem diagonal_terminal (hh : Probe h H) (hz : z ≤ 0) :
    Terminal (diagonalSolution h z) 1 := by
  refine ⟨zero_le_one,fun a ↦ ?_,fun a u hu ↦ ?_⟩
  · exact (measurable_const.sub
      ((measurable_const.mul (hh.measurable a)).mul measurable_id)).inv
  · exact scalar_bound hz (hh.range a u (Set.Ioo_subset_Icc_self hu)).1 hu.1.le

variable [Fintype ι]

theorem diagonal_resolves (hh : Probe h H) (hz : z ≤ 0) :
    Resolves separate h z (diagonalSolution h z) := by
  intro a u hu
  rw [advance,sum_eq_single a]
  · simp only [follow,separate,ite_true,mul_one,diagonalSolution]
    exact scalar_resolves hz (hh.range _ _ (Set.Ioo_subset_Icc_self hu)).1 hu.1.le
  · intro b _ hn
    simp [follow,separate,hn.symm]
  · simp

def jointExponent (c v : ι → ℝ) (z : ℝ) :=
  exp (∑ a, primitive z (c a) (v a) 1)

theorem exponent_analytic (c : ι → ℝ) (hv : ∀ a, 0 ≤ v a) :
    AnalyticOnNhd ℝ (jointExponent c v) (Set.Iio 0) :=
  fun _ hz ↦ (Finset.analyticAt_fun_sum _ fun a _ ↦
    primitive_analytic (hv a) zero_le_one (c a) _ hz).rexp

theorem diagonal_exponent (c : ι → ℝ) (hv : ∀ a, 0 ≤ v a) (hz : z ≤ 0) :
    jointExponent c v z =
      exp (∫ u in Set.Ioo 0 1, z * opening c (totalTest v) (diagonalSolution (totalTest v) z) u) := by
  have he (u : ℝ) :
      z * opening c (totalTest v) (diagonalSolution (totalTest v) z) u =
      ∑ a, fraction z (c a) (v a) u := by rw [opening,mul_sum]; rfl
  simp_rw [he,jointExponent]
  have hi (a : ι) (_ : a ∈ univ) : IntegrableOn (fraction z (c a) (v a)) (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (fraction_interval hz (hv a) le_rfl zero_le_one (c a))
  rw [integral_finsetSum _ hi]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [primitive_full hz (hv _),primitive,mul_one]

theorem totals_transform (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (hv : ∀ a, 0 ≤ v a)
    (hp : MomentArray l P (recordCoeff c separate (totalTest v))) (hz : z < 0) :
    Tendsto (fun u ↦ laplace (P u) z) l (𝓝 (jointExponent c v z)) := by
  let H := ∑ a, v a
  have hh : Probe (totalTest v) H := probe_const v
    (fun a ↦ ⟨hv a,single_le_sum (fun b _ ↦ hv b) (mem_univ a)⟩) (sum_nonneg fun a _ ↦ hv a)
  refine laplace_all hc separate_bound hh hp (exponent_analytic c hv) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he := (show z < 0 from hz).le
  exact ⟨_,_,diagonal_terminal hh he,diagonal_resolves hh he,diagonal_exponent c hv he⟩

end Occupation

end
end
end PolynomialVisits
