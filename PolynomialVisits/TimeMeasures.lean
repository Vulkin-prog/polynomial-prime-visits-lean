module

public import PolynomialVisits.MeasureTests
public import PolynomialVisits.WeightedVisits
public import PolynomialVisits.TimeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The discrete occupation measures and their exact integrals -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped NNReal Topology unitInterval BoundedContinuousFunction
variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {D : ι → ι → ℝ}
    {h : ι → ℝ → ℝ} {H u s t z : ℝ}

attribute [local instance] mass_borel mass_countable mass_metrizable
variable {g r : ι → C(I,ℝ)} {μ ν : ι → FiniteMeasure I}
variable {Ω F : Type*} {T j : ℕ} {Y : ℕ → Ω → F} {k : ι → ℕ → F}

def clamp (u : ℝ) : I := Set.projIcc 0 1 zero_le_one u

theorem clamp_continuous : Continuous clamp := continuous_projIcc (h := zero_le_one)

@[simp] theorem clamp_val (t : I) : clamp t.val = t := Set.projIcc_val _ _

theorem clamp_mem {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : (clamp u : ℝ) = u := by
  rw [clamp,Set.projIcc_of_mem _ hu]

def extendTest (g : ι → C(I,ℝ)) (a : ι) (u : ℝ) := g a (clamp u)

theorem extend_probe (hg : ∀ a t, 0 ≤ g a t) : Probe (extendTest g) (∑ a, ‖g a‖) := by
  have hc (a : ι) : Continuous (extendTest g a) := (g a).continuous.comp clamp_continuous
  refine ⟨sum_nonneg (fun _ _ ↦ norm_nonneg _),fun a ↦ (hc a).measurable,?_,
    fun a ↦ Eventually.of_forall fun _ _ ↦ (hc a).continuousAt⟩
  intro a t _
  exact ⟨hg a _,(le_abs_self _).trans (((g a).norm_coe_le_norm _).trans
    (single_le_sum (f := fun b ↦ ‖g b‖) (fun _ _ ↦ norm_nonneg _) (mem_univ a)))⟩

def visitMeasure (Y : ℕ → Ω → F) (k : ℕ → F) (T : ℕ) (M : ℝ) (x : Ω) : FiniteMeasure I :=
  ⟨∑ j ∈ Icc 1 T, ENNReal.ofReal (point Y k j x / M) •
    Measure.dirac (clamp (instant T j)),by
      constructor
      rw [_root_.sum_apply]
      simp only [_root_.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul,mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

def visits (Y : ℕ → Ω → F) (k : ι → ℕ → F) (T : ℕ) (M : ℝ) (x : Ω) (a : ι) :=
  visitMeasure Y (k a) T M x

omit [Fintype ι] in
theorem integrate_visits {M : ℝ} (hM : 0 ≤ M) (Y : ℕ → Ω → F) (k : ℕ → F) (x : Ω)
    (g : I → ℝ) :
    (∫ t, g t ∂(visitMeasure Y k T M x : Measure I)) =
      countAt Y k (fun j ↦ g (clamp (instant T j))) T x / M := by
  let μ := fun j ↦ ENNReal.ofReal (point Y k j x / M) •
    Measure.dirac (clamp (instant T j))
  change (∫ t, g t ∂∑ j ∈ Icc 1 T, μ j) = _
  rw [integral_finsetSum_measure (f := g) (μ := μ) (fun _ _ ↦
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),countAt,sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [μ]
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
    (div_nonneg (point_nonneg ..) hM),smul_eq_mul,mul_comm,← mul_div_assoc]

theorem test_visits {M : ℝ} (hM : 0 ≤ M) (Y : ℕ → Ω → F) (k : ι → ℕ → F) (x : Ω)
    (g : ι → C(I,ℝ)) :
    sampleTest g (visits Y k T M x) =
      combined Y k (readout (extendTest g) T) T x / M := by
  rw [sampleTest,combined,sum_div]
  exact sum_congr rfl fun a _ ↦ integrate_visits hM Y (k a) x (g a)

end Occupation

end
end
end PolynomialVisits
