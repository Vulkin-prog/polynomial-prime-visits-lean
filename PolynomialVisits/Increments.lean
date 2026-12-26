module

public import PolynomialVisits.Counts

/-! # Nested sums of independent Poisson variables

This is the probabilistic summation step in §5. The input may be the
Poisson variables attached to the primes or independent observations
on a canonical product space.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : κ → Ω → ℕ} {t : κ → ℝ≥0}

theorem poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases n <;> simp [Set.indicator]

theorem poisson_sum (hx : iIndepFun X μ) (hm : ∀ a, Measurable (X a))
    (hl : ∀ a, HasLaw (X a) (poissonMeasure (t a)) μ) (S : Finset κ) :
    HasLaw (∑ a ∈ S, X a) (poissonMeasure (∑ a ∈ S, t a)) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, poisson_zero]
    exact ⟨aemeasurable_const, by change μ.map (fun _ ↦ (0 : ℕ)) = _; simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_comm, add_comm (t a)]
    exact (hx.indepFun_finsetSum_of_notMem hm ha).hasLaw_add_poissonMeasure ih (hl a)

omit [IsProbabilityMeasure μ] in
theorem disjoint_sums (hx : iIndepFun X μ) (hm : ∀ a, Measurable (X a))
    {S T : Finset κ} (hst : Disjoint S T) :
    IndepFun (∑ a ∈ S, X a) (∑ a ∈ T, X a) μ := by
  have he (U : Finset κ) :
      (fun z : U → ℕ ↦ ∑ a, z a) ∘ (fun ω (a : U) ↦ X a ω) = ∑ a ∈ U, X a := by
    funext ω
    exact (sum_attach U (fun a ↦ X a ω)).trans (Finset.sum_apply ω U X).symm
  rw [← he S, ← he T]
  exact (hx.indepFun_finset S T hst hm).comp .of_discrete .of_discrete

/-- Coordinate independence and independent increments of nested sums.
In particular, empty increments have the right law. -/
theorem counts_of_array {Z : ι → κ → Ω → ℕ} {q : ι → κ → ℝ≥0}
    (hm : ∀ a k, Measurable (Z a k))
    (hl : ∀ a k, HasLaw (Z a k) (poissonMeasure (q a k)) μ)
    (hi : ∀ a, iIndepFun (Z a) μ)
    (hc : iIndepFun (fun a ω k ↦ Z a k ω) μ)
    (S : ℕ → Finset κ) (hs : Monotone S) (L M : ℕ) :
    Counts μ (fun a j ↦ ∑ k ∈ S j, q a k) (fun a j ↦ ∑ k ∈ S j, Z a k) L M := by
  classical
  constructor
  · intro a i _
    exact poisson_sum (hi a) (hm a) (hl a) (S i)
  · intro a i j _ _ hij
    refine ⟨∑ k ∈ S j \ S i, Z a k, (poisson_sum (hi a) (hm a) (hl a) _).aemeasurable,
      disjoint_sums (hi a) (hm a) (disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h), ?_⟩
    rw [add_comm, sum_sdiff (hs hij)]
  · intro i j _ _ _
    have hh := hc.comp (fun _ z ↦ (∑ k ∈ S i, z k, ∑ k ∈ S j, z k)) (by
      intro a
      exact (Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k).prodMk
        (Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k))
    convert! hh using 1
    funext a ω
    exact Prod.ext (Finset.sum_apply ω _ _) (Finset.sum_apply ω _ _)

variable [Fintype κ] [Fintype ι]

/-- Concrete model for any finite array of rates and increasing subsets. -/
theorem product_counts (q : ι → κ → ℝ≥0) (S : ℕ → Finset κ) (hs : Monotone S) (L M : ℕ) :
    Counts (Measure.pi (fun a ↦ Measure.pi (fun k ↦ poissonMeasure (q a k))))
      (fun a j ↦ ∑ k ∈ S j, q a k)
      (fun a j ↦ ∑ k ∈ S j, (fun ω : ι → κ → ℕ ↦ ω a k)) L M := by
  let P (a : ι) := Measure.pi (fun k ↦ poissonMeasure (q a k))
  have hl (a : ι) (k : κ) : HasLaw (fun ω : ι → κ → ℕ ↦ ω a k)
      (poissonMeasure (q a k)) (Measure.pi P) :=
    (measurePreserving_eval (fun l ↦ poissonMeasure (q a l)) k).hasLaw.comp
      (measurePreserving_eval P a).hasLaw
  refine counts_of_array (Z := fun a k (ω : ι → κ → ℕ) ↦ ω a k)
    (fun a k ↦ (measurable_pi_apply k).comp (measurable_pi_apply a)) hl ?_ ?_ S hs L M
  · intro a
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hl a k).aemeasurable)).mpr
    simp_rw [fun k ↦ (hl a k).map_eq]
    exact (measurePreserving_eval P a).map_eq
  · exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

end
end
end PolynomialVisits
