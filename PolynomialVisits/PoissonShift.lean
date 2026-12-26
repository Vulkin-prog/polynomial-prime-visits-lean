module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summation by parts for independent increments

An integrable function of the counts at two observation times may be
shifted in the first Poisson variable. No additional moment assumption
on the second increment is needed.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrability is part of every identity, including those of mean zero. -/
def HasMean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ ∫ ω, f ω ∂μ = a

namespace HasMean
variable {f g : Ω → ℝ} {a b : ℝ}

theorem one [IsProbabilityMeasure μ] : HasMean μ (fun _ ↦ 1) 1 :=
  ⟨integrable_const _, by simp⟩

theorem sub (hf : HasMean μ f a) (hg : HasMean μ g b) :
    HasMean μ (fun ω ↦ f ω - g ω) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem add (hf : HasMean μ f a) (hg : HasMean μ g b) :
    HasMean μ (fun ω ↦ f ω + g ω) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (c : ℝ) (hf : HasMean μ f a) : HasMean μ (fun ω ↦ c * f ω) (c*a) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

theorem congr (hf : HasMean μ f a) (he : ∀ ω, g ω = f ω) (hab : b = a) :
    HasMean μ g b := (funext he).symm ▸ hab.symm ▸ hf

theorem discrete [Countable Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] :
    HasMean μ f a ↔ HasSum (fun x ↦ μ.real {x} * f x) a := by
  have hi : Integrable f μ ↔ Summable (fun x ↦ μ.real {x} * f x) := by
    conv => lhs; rw [← μ.sum_smul_dirac]
    rw [integrable_sum_dirac_iff (fun _ ↦ measure_ne_top _ _)]
    conv => rhs; rw [← summable_norm_iff]
    simp only [norm_mul, Real.norm_eq_abs, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
  constructor
  · rintro ⟨hf, rfl⟩
    rw [integral_countable hf]
    exact (hi.mp hf).hasSum
  · intro hs
    have hf := hi.mpr hs.summable
    exact ⟨hf, by rw [integral_countable hf]; exact hs.tsum_eq⟩

theorem comp_iff {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ν : Measure S} {X : Ω → S} (hl : HasLaw X ν μ) (k : S → ℝ) :
    HasMean μ (fun ω ↦ k (X ω)) a ↔ HasMean ν k a := by
  unfold HasMean
  change Integrable (k ∘ X) μ ∧ (∫ ω, (k ∘ X) ω ∂μ) = a ↔ _
  rw [hl.integral_comp .of_discrete, ← integrable_map_measure .of_discrete hl.aemeasurable, hl.map_eq]

end HasMean

theorem poisson_mass_succ (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n+1} * (↑(n+1 : ℕ) : ℝ) =
      (r : ℝ) * (poissonMeasure r).real {n} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Shift the first count in a product law. -/
theorem poisson_prod_shift (r : ℝ≥0) (ν : Measure ℕ) [IsFiniteMeasure ν]
    (f : ℕ → ℕ → ℝ) {a : ℝ}
    (hf : HasMean ((poissonMeasure r).prod ν) (fun z ↦ f z.1 z.2) a) :
    HasMean ((poissonMeasure r).prod ν) (fun z ↦ z.1 * f (z.1-1) z.2) (r*a) := by
  rw [HasMean.discrete] at hf ⊢
  let g (z : ℕ × ℕ) := (z.1+1, z.2)
  have hg : Function.Injective g := by
    rintro ⟨m,y⟩ ⟨n,z⟩ e
    simpa [g] using e
  apply (hg.hasSum_iff _).mp
  · refine (hf.mul_left (r : ℝ)).congr_fun ?_
    rintro ⟨n,y⟩
    simp only [Function.comp_apply, g, Nat.add_sub_cancel]
    simp only [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    have h := poisson_mass_succ r n
    simp only [measureReal_def] at h
    rw [← mul_assoc _ (↑(n+1 : ℕ) : ℝ), mul_right_comm _ _ (↑(n+1 : ℕ) : ℝ), h]
    ring
  · rintro ⟨_|n, y⟩ hz
    · simp
    · exact (hz ⟨(n,y), rfl⟩).elim

/-- Poisson integration by parts on the first observation. -/
theorem poisson_shift [IsProbabilityMeasure μ] {r : ℝ≥0} {X Y : Ω → ℕ}
    (hx : HasLaw X (poissonMeasure r) μ) (hy : AEMeasurable Y μ) (hxy : IndepFun X Y μ)
    (f : ℕ → ℕ → ℝ) {a : ℝ} (hf : HasMean μ (fun ω ↦ f (X ω) (Y ω)) a) :
    HasMean μ (fun ω ↦ X ω * f (X ω-1) (Y ω)) (r*a) := by
  have hl : HasLaw (fun ω ↦ (X ω,Y ω)) ((poissonMeasure r).prod (μ.map Y)) μ :=
    ⟨hx.aemeasurable.prodMk hy, by rw [hxy.map_prod_eq_prod_map_map hx.aemeasurable hy, hx.map_eq]⟩
  exact (HasMean.comp_iff hl (fun z ↦ z.1 * f (z.1-1) z.2)).mpr
    (poisson_prod_shift r (μ.map Y) f ((HasMean.comp_iff hl (fun z ↦ f z.1 z.2)).mp hf))

end
end
end PolynomialVisits
