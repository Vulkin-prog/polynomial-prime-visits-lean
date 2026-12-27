module

public import PolynomialVisits.StepLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local and increment estimates needed on a short window -/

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

def past (X : ℕ → Ω → ℤ) (i : ℕ) (z : Ω) (a : Fin (i+1)) := X a.val z

def centered (X : ℕ → Ω → ℤ) (m R : ℝ) (i j : ℕ) :=
  {z | |(((X j-X i) z : ℤ):ℝ) - ((j:ℝ)-i)*m| ≤ R}

structure Model (μ : Measure Ω) (X : ℕ → Ω → ℤ) (T m C : ℝ) (n : ℕ) : Prop where
  length : 1 ≤ n
  base : (n:ℝ) ≤ T
  cost : 1 ≤ C
  peak : ∀ i, i < n → ∀ k, √T * hitProb μ (X i) k ≤ C
  indep : ∀ i j, i < j → j < n → IndepFun (past X i) (X j-X i) μ
  smooth : ∀ i j, i < j → j < n → ∀ k l : ℤ,
    ((j:ℝ)-i) * |hitProb μ (X j-X i) k - hitProb μ (X j-X i) l| ≤ C * |(k:ℝ)-l|
  returns : ∀ i j, i < j → j < n → C ≤ (j:ℝ)-i →
    1 ≤ C * μ.real (centered X m (2*√n) i j)

def Follows (k : ℕ → ℤ) (n : ℕ) (m A : ℝ) :=
  ∀ i, i < n → |(k i:ℝ) - k 0 - (i:ℝ)*m| ≤ A * √n

variable (D : Model μ X T m C n)
include D

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.pair (h : i < j) (hj : j < n) :
    IndepFun (X i) (X j-X i) μ :=
  (D.indep i j h hj).comp (measurable_pi_apply (⟨i,by omega⟩ : Fin (i+1))) measurable_id

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.positive : 0 < T :=
  lt_of_lt_of_le (Nat.cast_pos.mpr D.length) D.base

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem Model.nonneg : 0 ≤ C := zero_le_one.trans D.cost

end Short

end
end
end PolynomialVisits
