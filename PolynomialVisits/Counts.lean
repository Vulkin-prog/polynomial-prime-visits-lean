module

public import PolynomialVisits.TwoTimes
public import PolynomialVisits.CharlierKernel
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Charlier correlations in independent coordinates

Only two-time laws are used. No independence between the test variable
and the process is required, nor a joint law at three or more times.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h : ℕ}

/-- The two-time hypotheses for the Charlier bound. The coordinate
independence refers to pairs, not just to the two separate marginals. -/
structure Counts (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ) (L M : ℕ) : Prop where
  law : ∀ a i, i ∈ Icc L M → HasLaw (N a i) (poissonMeasure (r a i)) μ
  inc : ∀ a i j, i ∈ Icc L M → j ∈ Icc L M → i ≤ j →
    ∃ Y : Ω → ℕ, AEMeasurable Y μ ∧ IndepFun (N a i) Y μ ∧ N a i + Y =ᵐ[μ] N a j
  coords : ∀ i j, i ∈ Icc L M → j ∈ Icc L M → i ≤ j →
    iIndepFun (fun a ω ↦ (N a i ω, N a j ω)) μ

variable [Fintype ι]

/-- Product of normalized Charlier polynomials at a fixed time. -/
def polyAt (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ) (i : ℕ) (α : ι → ℕ) (ω : Ω) : ℝ :=
  ∏ a, charlier (r a i) (α a) (N a i ω)

namespace Counts
variable [IsProbabilityMeasure μ] (hn : Counts μ r N L M)
  (ht : Rates (fun a i ↦ (r a i : ℝ)) L M h)
  {i j : ℕ} (hi : i ∈ Icc L M) (hj : j ∈ Icc L M)

include hn ht hi hj

theorem pair_formula (hij : i ≤ j) (α β : ι → ℕ) :
    (∫ ω, polyAt r N i α ω * polyAt r N j β ω ∂μ) =
      ∏ a, if α a = β a then (Real.sqrt ((r a i : ℝ)/r a j)) ^ α a else 0 := by
  let f (a : ι) (p : ℕ × ℕ) := charlier (r a i) (α a) p.1 * charlier (r a j) (β a) p.2
  have hh := (hn.coords i j hi hj hij).integral_fun_prod_comp (f := f)
    (fun a ↦ (hn.law a i hi).aemeasurable.prodMk (hn.law a j hj).aemeasurable)
    (fun _ ↦ .of_discrete)
  simp only [polyAt, ← prod_mul_distrib]
  refine hh.trans (prod_congr rfl fun a _ ↦ ?_)
  obtain ⟨Y, hy, hx, he⟩ := hn.inc a i j hi hj hij
  have hpair := charlier_pair (hn.law a i hi) hy hx ((hn.law a j hj).congr he)
    (ht.pos a i hi) (ht.pos a j hj) (α a) (β a)
  refine (integral_congr_ae ?_).trans hpair.2
  filter_upwards [he] with ω hw
  change _ * charlier _ _ (N a j ω) = _
  rw [← hw]

theorem same (α : ι → ℕ) :
    (∫ ω, polyAt r N i α ω * polyAt r N j α ω ∂μ) =
      corr (fun a k ↦ (r a k : ℝ)) α i j := by
  rcases le_total i j with hij | hji
  · rw [hn.pair_formula ht hi hj hij]
    simp only [corr, min_eq_left hij, max_eq_right hij, ite_true]
  · simp_rw [mul_comm (polyAt r N i α _)]
    rw [hn.pair_formula ht hj hi hji, corr_symm α _ i j]
    simp only [corr, min_eq_left hji, max_eq_right hji, ite_true]

theorem other (α β : ι → ℕ) (hα : α ≠ β) :
    (∫ ω, polyAt r N i α ω * polyAt r N j β ω ∂μ) = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hα
  rcases le_total i j with hij | hji
  · rw [hn.pair_formula ht hi hj hij]
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  · simp_rw [mul_comm (polyAt r N i α _)]
    rw [hn.pair_formula ht hj hi hji]
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha.symm)

omit hj in
theorem norm_sq (α : ι → ℕ) : (∫ ω, polyAt r N i α ω ^ 2 ∂μ) = 1 := by
  simp_rw [sq]
  rw [hn.same ht hi hi, corr]
  refine prod_eq_one fun a _ ↦ ?_
  simp only [min_self, max_self, div_self (ht.pos a i hi).ne', Real.sqrt_one, one_pow]

omit hj in
theorem memLp (α : ι → ℕ) : MemLp (polyAt r N i α) 2 μ := by
  have hm : AEStronglyMeasurable (polyAt r N i α) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun a _ ↦
      (Measurable.of_discrete (f := charlier (r a i) (α a))).aestronglyMeasurable.comp_aemeasurable
        (hn.law a i hi).aemeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  by_contra he
  exact one_ne_zero ((hn.norm_sq ht hi α).symm.trans (integral_undef he))

end Counts
end
end
end PolynomialVisits
