module

public import PolynomialVisits.PathSupport
public import PolynomialVisits.SignedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real phases for the absolute sum of weighted responses -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

def displaced (X : ℕ → Ω → ℤ) (W : Ω → ℤ) (i : ℕ) (z : Ω) := X i z - W z

def realAt (μ : Measure Ω) (F : Ω → ℝ) (U : Ω → ℤ) (x : ℤ) :=
  ∫ z, {z | U z = x}.indicator F z ∂μ

def line (μ : Measure Ω) (F : Ω → ℂ) (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (i : ℕ) :=
  weightedLaw μ F (X i) (k i)

def change (μ : Measure Ω) (F : Ω → ℝ) (X : ℕ → Ω → ℤ) (W : Ω → ℤ)
    (k : ℕ → ℤ) (i : ℕ) :=
  realAt μ F (displaced X W i) (k i) - realAt μ F (X i) (k i)

def chooseSign (v : ℕ → ℝ) (T : ℝ) (i : ℕ) :=
  (if 0 ≤ v i then 1 else -1) * (√(T+i)/√T)

theorem signs_le (ht : 0 < T) (hi : (i:ℝ) ≤ T) (v : ℕ → ℝ) :
    |chooseSign v T i| ≤ 2 := by
  have hh : √(T+i) ≤ 2*√T := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt ht.le]
    linarith
  rw [chooseSign,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(T+i)/√T)]
  split <;> simpa using (div_le_iff₀ (sqrt_pos_of_pos ht)).mpr hh

theorem signs_eq (ht : 0 < T) (v : ℕ → ℝ) (i : ℕ) :
    √(T+i) * |v i| = √T * (chooseSign v T i * v i) := by
  have hh := sqrt_pos_of_pos ht
  unfold chooseSign
  split
  · rename_i h;rw [abs_of_nonneg h];field_simp
  rename_i h;rw [abs_of_neg (not_le.mp h)];field_simp

variable {W : Ω → ℤ} {F : Ω → ℝ} (hf : ∀ z, |F z| ≤ 1)
include hf

theorem change_int (X : ℕ → Ω → ℤ) (W : Ω → ℤ) (k : ℕ → ℤ) (i : ℕ) :
    Integrable (fun z ↦ F z * diff X k (W z) i z) μ :=
  bounded (a := 1) fun z ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf z)).trans (diff_bound ..)

theorem change_eq (X : ℕ → Ω → ℤ) (W : Ω → ℤ) (k : ℕ → ℤ) (i : ℕ) :
    change μ F X W k i = ∫ z, F z * diff X k (W z) i z ∂μ := by
  rw [change,realAt,realAt,←integral_sub
    ((bounded hf).indicator (Set.to_countable _).measurableSet)
    ((bounded hf).indicator (Set.to_countable _).measurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [Set.indicator,Set.mem_ofPred_eq,displaced,sub_eq_iff_eq_add,diff,pulse]
  split_ifs <;> ring

theorem signs_identity (ht : 0 < T) (X : ℕ → Ω → ℤ) (W : Ω → ℤ) (k : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, √(T+i) * |change μ F X W k i| =
      √T * ∫ z, F z * selected X k W (chooseSign (change μ F X W k) T) n z ∂μ := by
  let d := chooseSign (change μ F X W k) T
  have he (z) : F z * selected X k W d n z =
      ∑ i ∈ range n, d i * (F z * diff X k (W z) i z) := by
    rw [selected,response,mul_sum]
    exact sum_congr rfl fun i _ ↦ mul_left_comm ..
  change _ = √T * ∫ z, F z * selected X k W d n z ∂μ
  simp only [he]
  rw [integral_finsetSum _ (fun i _ ↦ (change_int hf X W k i).const_mul (d i)),mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [signs_eq ht,integral_const_mul,←change_eq hf]

variable {P : ℝ} (D : Regular μ X T m C n) (hp : 1 ≤ P)
  (hw : ∀ z, |(W z:ℝ)| ≤ 2^depth P n)

include D hp hw in
theorem Regular.real_select (hk : Follows k n m A) (ha : 0 ≤ A) :
    ∑ i ∈ range n, √(T+i) * |change μ F X W k i| ≤ selectionPrice C A P * n * rate n := by
  let d := chooseSign (change μ F X W k) T
  have hd (i : ℕ) (hi : i < n) : |d i| ≤ 2 :=
    signs_le D.positive ((Nat.cast_le.mpr hi.le).trans D.base) _
  rw [signs_identity hf D.positive]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)) (D.select hp hw hd hk ha)
  have he (z) : |F z * selected X k W d n z| ≤ |selected X k W d n z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf z)
  refine integral_mono (bounded (fun z ↦ (he z).trans (selected_le ..)))
    (bounded (selected_le X k W d n)).abs ?_
  exact fun z ↦ (le_abs_self _).trans (he z)

end Short

end
end
end PolynomialVisits
