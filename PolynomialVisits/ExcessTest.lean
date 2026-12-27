module

public import PolynomialVisits.CountTransfer
public import PolynomialVisits.DualWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common test of the integers witnessing excess at every scale -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter Matrix
open scoped NNReal Topology
variable {Ω ι κ : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i j T d q : ℕ} {Y : ℕ → Ω → κ → ℤ}
    {K R C : ℝ} {m : κ → ℝ} {V : Matrix κ κ ℝ} {k : ℕ → κ → ℤ}
variable {Z : ℕ → Ω → κ → ℤ} {D A U : ℝ} {F : Ω → ℂ}

def aboveMean {Ω E : Type*} (d : ℕ) (Z : ℕ → Ω → E) (k : ℕ → E)
    (T : ℕ) (A : ℝ) (ω : Ω) : ℂ :=
  if A < ratio d Z k T ω then 1 else 0

def testedAt (μ : Measure Ω) (Z : ℕ → Ω → κ → ℤ) (k : ℕ → κ → ℤ)
    (d : ℕ) (A : ℝ) (F : Ω → ℂ) (j : ℕ) :=
  (atomScale d j:ℂ) * weightedLaw μ F (Z j) (k j) - (A:ℂ) * (∫ ω, F ω ∂μ)

theorem aboveMean_le {S E : Type*} (d : ℕ) (Z : ℕ → S → E) (k : ℕ → E)
    (T : ℕ) (A : ℝ) (z : S) : ‖aboveMean d Z k T A z‖ ≤ 1 := by
  unfold aboveMean
  split <;> simp

theorem aboveMean_integrable (hz : ∀ j ∈ Icc 1 T, Measurable (Z j)) (k : ℕ → κ → ℤ)
    (d : ℕ) (A : ℝ) : Integrable (aboveMean d Z k T A) μ := by
  have hm : Measurable (aboveMean d Z k T A) := Measurable.ite
    (measurableSet_lt measurable_const (ratio_meas hz d k)) measurable_const measurable_const
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall (aboveMean_le _ _ _ _ _))

omit [Fintype κ] in
theorem aboveMean_mul {S : Type*} (Z : ℕ → S → κ → ℤ) (k : ℕ → κ → ℤ)
    (d : ℕ) (ht : 0 < T) (A : ℝ) (z : S) :
    (countAt Z k 1 T z - A * visitMass d T : ℂ) * aboveMean d Z k T A z =
      (visitMass d T:ℂ) * (excess A (ratio d Z k T z):ℂ) := by
  have hp := visitMass_pos d ht
  rw [aboveMean,excess]
  split
  next h =>
    rw [max_eq_left (sub_nonneg.mpr h.le),mul_one,ratio]
    push_cast
    have hh : (visitMass d T : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp

theorem test_sum (hz : ∀ j ∈ Icc 1 T, Measurable (Z j)) (k : ℕ → κ → ℤ)
    (d : ℕ) (ht : 0 < T) (A : ℝ) :
    (∑ j ∈ Icc 1 T, ((1 / atomScale d j:ℝ):ℂ) *
      testedAt μ Z k d A (aboveMean d Z k T A) j) =
      (visitMass d T:ℂ) * (surplus μ A (ratio d Z k T):ℂ) := by
  let F := aboveMean d Z k T A
  have hi : Integrable F μ := aboveMean_integrable hz k d A
  let f (j : ℕ) := {u | Z j u = k j}.indicator F
  have hf : ∀ j ∈ Icc 1 T, Integrable (f j) μ :=
    fun j hj ↦ hi.indicator (hz j hj (measurableSet_singleton _))
  have he : (∑ j ∈ Icc 1 T, ((1 / atomScale d j:ℝ):ℂ) * testedAt μ Z k d A F j) =
      (∑ j ∈ Icc 1 T, ∫ ω, f j ω ∂μ) - (A:ℂ) * visitMass d T * ∫ ω, F ω ∂μ := by
    rw [visitMass_eq,Complex.ofReal_sum,mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hp : (atomScale d j:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (scale_pos_time (mem_Icc.mp hj).1).ne'
    rw [testedAt,weightedLaw,Complex.ofReal_div,Complex.ofReal_one]
    dsimp only [f]
    field_simp
  rw [he,← integral_finsetSum _ hf,← integral_const_mul,← integral_sub
    (integrable_finsetSum _ hf) (hi.const_mul _),surplus,← integral_complex_ofReal,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← aboveMean_mul Z k d ht A ω,sub_mul,count_complex,sum_mul]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  simp [f,visit,Set.indicator,F]

universe u

/-- A fixed (per horizon) event violates any proposed improved energy bound.
No measurability restrictions are imposed on the dependence between the two paths. -/
theorem sharp_test [DecidableEq κ] (hd : Fintype.card κ = 1 ∨ Fintype.card κ = 2)
    (hv : V.PosDef) (m : κ → ℝ) (K C R D : ℝ)
    {v : ℕ → ℝ} (hp : ∀ j, 0 < j → 0 < v j) (ht : Tendsto v atTop atTop) (U : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ {S : Type u} [MeasurableSpace S]
      {ν : Measure S} [IsProbabilityMeasure ν] {Y Z : ℕ → S → κ → ℤ} {b : ℕ → κ → ℤ},
      GaussianWalk ν T Y m V K C → Central m R b T →
      (∀ j ∈ Icc 1 T, Measurable (Z j)) →
      (∫ z, |countAt Z b 1 T z - countAt Y b 1 T z| ∂ν) ≤ √(visitMass (Fintype.card κ) T) * D →
      U < energy (Fintype.card κ) v
        (testedAt ν Z b (Fintype.card κ) (center V)
          (aboveMean (Fintype.card κ) Z b T (center V))) T := by
  let d := Fintype.card κ
  let A := center V
  have ha : 0 < margin d A := margin_pos hd (center_pos hv)
  have he := energy_large hd hp ht (show 0 < margin d A / 4 by positivity) U
  filter_upwards [he,arithmetic_surplus.{u} hd hv m K C R D,
    eventually_gt_atTop 0] with T he' hs hT
  intro S _ ν _ Y Z b hw hb hz h
  have hh := hs hw hb hz h
  refine he' _ ?_
  rw [test_sum hz b _ hT,norm_mul,Complex.norm_real,Real.norm_of_nonneg (visitMass_nonneg ..),
    Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _))
    (visitMass_nonneg ..)

end Occupation

end
end
end PolynomialVisits
