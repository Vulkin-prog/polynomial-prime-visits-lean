module

public import PolynomialVisits.ShortModel
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic summation of a triangular covariance bound -/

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

def ell (n : ℕ) := 1 + log n

theorem ell_one (hn : 1 ≤ n) : 1 ≤ ell n :=
  le_add_of_nonneg_right (log_nonneg (Nat.one_le_cast.mpr hn))

theorem ell_sqrt (hn : 1 ≤ n) : ell n ≤ 2*√n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at h
  unfold ell; linarith

theorem short_sum (hj : j ≤ n) (hn : 1 ≤ n) :
    ∑ i ∈ range j, ((j:ℝ)-i)⁻¹ ≤ ell n := by
  have he : ∑ i ∈ range j, ((j:ℝ)-i)⁻¹ = (harmonic j:ℝ) := by
    rw [←sum_range_reflect,harmonic]
    push_cast
    refine sum_congr rfl fun i hi ↦ ?_
    have h := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ j-1),Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    congr 1
    ring
  rw [he]
  by_cases hz : j = 0
  · subst j; simpa [harmonic] using (zero_le_one.trans (ell_one hn))
  exact (harmonic_le_one_add_log j).trans
    (add_le_add_right (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (Nat.cast_le.mpr hj)) 1)

theorem triangle (f : ℕ → ℕ → ℝ) (hn : 1 ≤ n) (ha : 0 ≤ A)
    (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, i < n → f i i ≤ C)
    (hp : ∀ i j, i < j → j < n → f i j ≤ A / ((j:ℝ)-i)) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i j ≤ n * (C + 2*A*ell n) := by
  suffices hh : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ range k, ∑ j ∈ range k, f i j ≤ k * (C + 2*A*ell n) from hh n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := ih (by omega)
    simp only [sum_range_succ,sum_add_distrib]
    have hb : ∑ i ∈ range k, f i k ≤ A*ell n := by
      refine (sum_le_sum (fun i hi ↦ hp i k (mem_range.mp hi) hk)).trans ?_
      simp_rw [div_eq_mul_inv,←mul_sum]
      exact mul_le_mul_of_nonneg_left (short_sum (by omega : k ≤ n) hn) ha
    rw [show (∑ j ∈ range k, f k j) = ∑ j ∈ range k, f j k from
      sum_congr rfl (fun j _ ↦ hs k j),Nat.cast_succ]
    linarith [hd k hk]

end Short

end
end
end PolynomialVisits
