module

public import PolynomialVisits.ShiftSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A single exponential moment for the common shift -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

def geometricMass := ∑' i : ℤ, (1/2:ℝ) ^ i.natAbs

theorem geometricMass_nonneg : 0 ≤ geometricMass := tsum_nonneg fun _ ↦ by positivity

omit [DecidableEq ι] in
/-- Summing a geometric majorant over an arbitrary set of lattice sites. -/
theorem geometric_bound (W : Finset (ι → ℤ)) :
    ∑ w ∈ W, (1/2:ℝ) ^ length₁ w ≤ geometricMass ^ Fintype.card ι := by
  have hh : Summable (fun i : ℤ ↦ (1/2:ℝ) ^ i.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let t (a : ι) := W.image (fun w ↦ w a)
  have he : W ⊆ Fintype.piFinset t :=
    fun w hw ↦ Fintype.mem_piFinset.mpr fun a ↦ mem_image_of_mem _ hw
  have hg (w : ι → ℤ) : (1/2:ℝ) ^ length₁ w = ∏ a, (1/2:ℝ) ^ (w a).natAbs := by
    rw [length₁, prod_pow_eq_pow_sum]
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun w ↦ (1/2:ℝ) ^ length₁ w)
    he (fun _ _ _ ↦ by positivity)
  refine hu.trans ?_
  simp_rw [hg]
  rw [← prod_univ_sum t (fun _ i ↦ (1/2:ℝ) ^ i.natAbs)]
  simpa using prod_le_prod₀ (s := (univ : Finset ι))
    (f := fun a ↦ ∑ i ∈ t a, (1/2:ℝ) ^ i.natAbs)
    (g := fun _ ↦ geometricMass) (fun _ _ ↦ by positivity)
    (fun a _ ↦ hh.sum_le_tsum (t a) (fun _ _ ↦ by positivity))

def ShiftMoment (μ : Measure Ω) (U : Ω → ι → ℤ) (C : ℝ) :=
  Integrable (fun ω ↦ (32:ℝ)^length₁ (U ω)) μ ∧ (∫ ω, (32:ℝ)^length₁ (U ω) ∂μ) ≤ C

omit [DecidableEq ι] in
theorem mean_shift (hU : Measurable U) (C : ℝ) :
    HasMean μ (fun ω ↦ (32:ℝ)^length₁ (U ω)) C ↔
      HasSum (fun w ↦ μ.real {ω | U ω = w} * 32 ^ length₁ w) C := by
  have hl : ProbabilityTheory.HasLaw U (μ.map U) μ := ⟨hU.aemeasurable, rfl⟩
  rw [HasMean.comp_iff hl (fun w ↦ (32:ℝ)^length₁ w), HasMean.discrete]
  have he (w : ι → ℤ) : (μ.map U).real {w} = μ.real {ω | U ω = w} :=
    (hl.measureReal_eq (p := fun v ↦ v = w) (measurableSet_singleton w)).symm
  simp_rw [he]

omit [DecidableEq ι] in
theorem ShiftMoment.budget {C : ℝ} (hm : ShiftMoment μ U C) (hU : Measurable U) :
    shiftBudget μ U (√(geometricMass ^ Fintype.card ι) * √C) := by
  intro W
  let f (w : ι → ℤ) := (1/2:ℝ)^length₁ w
  let g (w : ι → ℤ) := μ.real {ω | U ω = w} * (32:ℝ)^length₁ w
  have hf (w) : 0 ≤ f w := by unfold f; positivity
  have hg (w) : 0 ≤ g w := mul_nonneg measureReal_nonneg (by positivity)
  have hs : HasSum g (∫ ω, (32:ℝ)^length₁ (U ω) ∂μ) :=
    (mean_shift hU _).mp ⟨hm.1,rfl⟩
  have hu : ∑ w ∈ W, g w ≤ C :=
    (hs.summable.sum_le_tsum W (fun w _ ↦ hg w)).trans (hs.tsum_eq.le.trans hm.2)
  refine le_trans (sum_le_sum (g := fun w ↦ √(f w) * √(g w)) ?_) ?_
  · intro w _
    rw [← sqrt_mul (hf _)]
    apply sqrt_le_sqrt
    unfold f g
    rw [mul_left_comm, ← mul_pow]
    rw [mul_comm (8 ^ length₁ w)]
    gcongr
    norm_num
  exact (sum_sqrt_mul_sqrt_le W hf hg).trans
    (mul_le_mul (sqrt_le_sqrt (geometric_bound W)) (sqrt_le_sqrt hu)
      (sqrt_nonneg _) (sqrt_nonneg _))

def shiftConstant (A c : ℝ) (r : ℕ) :=
  A * exp (exp (log 64 / c) * log 64) * geometricMass^r

theorem shift_scalar {A c p : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (n : ℕ)
    (hu : p ≤ A * exp (-c * n * log (2+n))) :
    p * 32^n ≤ A * exp (exp (log 64 / c) * log 64) * (1/2:ℝ)^n := by
  have hn : (0:ℝ) ≤ n := by positivity
  have he : n * (log 64 - c * log (2 + (n:ℝ))) ≤ exp (log 64 / c) * log 64 := by
    by_cases h : (2 + (n:ℝ)) ≤ exp (log 64 / c)
    · apply mul_le_mul _ _ _ (by positivity)
      · linarith
      · exact sub_le_self _ (mul_nonneg hc.le (log_nonneg (by linarith)))
      · apply sub_nonneg.mpr
        exact (mul_comm _ _).le.trans ((le_div_iff₀ hc).mp
          ((log_le_iff_le_exp (by positivity)).mpr h))
    · have h' := (div_lt_iff₀ hc).mp (lt_of_not_ge (mt (log_le_iff_le_exp (by positivity)).mp h))
      exact (mul_nonpos_of_nonneg_of_nonpos hn (by linarith : log 64 - c * log (2 + (n:ℝ)) ≤ 0)).trans
        (mul_nonneg (exp_pos _).le (log_nonneg (by norm_num)))
  have hh : (32:ℝ)^n = (exp (n * log 64)) * (1/2)^n := by
    rw [exp_natCast_mul, exp_log (by norm_num), ← mul_pow]
    norm_num
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (32:ℝ)^n)).trans ?_
  rw [hh, ← mul_assoc, mul_assoc A, ← exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hA
  rw [exp_le_exp]
  linarith

omit [DecidableEq ι] in
/-- The superexponential point-mass estimate of §5 provides a uniform
constant even when the same shift is used for every time. -/
theorem ShiftMoment.of_law {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hU : Measurable U)
    (hu : ∀ w, μ.real {ω | U ω = w} ≤
      A * exp (-c * length₁ w * log (2 + (length₁ w:ℝ)))) :
    ShiftMoment μ U (shiftConstant A c (Fintype.card ι)) := by
  let f (w : ι → ℤ) := μ.real {ω | U ω = w} * 32 ^ length₁ w
  have hf : 0 ≤ f := fun w ↦ mul_nonneg measureReal_nonneg (by positivity)
  have he (W : Finset (ι → ℤ)) : ∑ w ∈ W, f w ≤ shiftConstant A c (Fintype.card ι) := by
    refine (sum_le_sum (s := W) fun w _ ↦ shift_scalar hA hc (length₁ w) (hu w)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric_bound W) (by positivity)
  have ht := summable_of_sum_le hf he
  have hs := (mean_shift hU _).mpr ht.hasSum
  exact ⟨hs.1, hs.2.le.trans (ht.tsum_le_of_sum_le he)⟩

end
end
end PolynomialVisits
