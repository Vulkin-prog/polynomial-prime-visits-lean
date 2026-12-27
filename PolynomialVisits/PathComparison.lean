module

public import PolynomialVisits.PathException
public import PolynomialVisits.RadiusTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two short-window estimates for a coupled pair of integer paths -/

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

variable {P K : ℝ} (D : Regular μ X T m C n) (Q : Link μ X Y T K P n)
  (hp : 1 ≤ P) (hk : Follows k n m A) (ha : 0 ≤ A)

omit [IsProbabilityMeasure μ] in
theorem line_one (μ : Measure Ω) (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (i : ℕ) :
    line μ (fun _ ↦ 1) X k i = (hitProb μ (X i) (k i):ℂ) := by
  rw [line,weightedLaw,integral_indicator_const _ (Set.to_countable _).measurableSet,
    Complex.real_smul,mul_one,hitProb]

include D Q hp hk ha in
theorem Regular.level_sum (g : ℕ → ℝ)
    (hg : ∀ i, i < n → √(T+i)*|√(T+i)*hitProb μ (X i) (k i)-g i| ≤ C) :
    ∑ i ∈ range n, |√(T+i)*hitProb μ (Y i) (k i)-g i| ≤
      (transferPrice C A P K + C)*n*rate n := by
  have hh := D.transfer (F := fun _ ↦ 1) (fun _ ↦ norm_one.le) Q hp hk ha
  unfold Close at hh
  simp only [line_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have hm (i : ℕ) (hi : i ∈ range n) :
      |√(T+i)*hitProb μ (Y i) (k i)-g i| ≤
        √(T+i)*|hitProb μ (Y i) (k i)-hitProb μ (X i) (k i)| + C*rate n := by
    refine (abs_sub_le _ (√(T+i)*hitProb μ (X i) (k i)) _).trans ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    refine add_le_add le_rfl ?_
    have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr D.length
    have hu : √n ≤ √(T+i) := sqrt_le_sqrt (D.base.trans (le_add_of_nonneg_right (by positivity)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (level_le_rate D.length) D.nonneg)
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (hg i (mem_range.mp hi))
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  linarith

end Short

end
end
end PolynomialVisits
