module

public import PolynomialVisits.SelectedResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Successive bisection of the range of admissible displacements -/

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

def hop (W : Ω → ℤ) (p : ℕ) (z : Ω) : ℤ :=
  if 0 ≤ W z then 2^p else -(2^p)

def rest (W : Ω → ℤ) (p : ℕ) (z : Ω) := W z - hop W p z

def moved (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ) (d : ℕ → ℝ)
    (n p : ℕ) (z : Ω) :=
  selected X (fun i ↦ k i+hop W p z) (rest W p) d n z

variable {W : Ω → ℤ} {d : ℕ → ℝ} {p : ℕ}

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem rest_le (hw : ∀ z, |W z| ≤ 2^(p+1)) (z : Ω) :
    |rest W p z| ≤ 2^p := by
  have hh := hw z
  rw [pow_succ,abs_le] at hh
  rw [abs_le]
  unfold rest hop
  split <;> omega

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem hop_identity (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ)
    (d : ℕ → ℝ) (n p : ℕ) (z : Ω) :
    selected X k W d n z =
      selected X k (hop W p) d n z + moved X k W d n p z := by
  unfold moved selected response
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold diff rest
  rw [show k i + hop W p z + (W z - hop W p z) = k i + W z by omega]
  ring

theorem moved_sq (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ)
    (d : ℕ → ℝ) (n p : ℕ) : Integrable (fun z ↦ moved X k W d n p z ^ 2) μ :=
  bounded (a := (∑ i ∈ range n, |d i|)^2) fun z ↦ by
    rw [abs_pow]
    unfold moved
    exact pow_le_pow_left₀ (abs_nonneg _) (selected_le ..) _

theorem moved_cost (X : ℕ → Ω → ℤ) (k : ℕ → ℤ) (W : Ω → ℤ)
    (d : ℕ → ℝ) (n p : ℕ) :
    cost μ T (moved X k W d n p) ≤
      cost μ T (selected X (fun i ↦ k i+2^p) (rest W p) d n) +
      cost μ T (selected X (fun i ↦ k i+ -(2^p)) (rest W p) d n) := by
  refine cost_union (moved_sq ..) (selected_sq ..) (selected_sq ..) fun z ↦ ?_
  by_cases h : 0 ≤ W z
  · simp only [moved,hop,h,ite_true]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simp only [moved,hop,h,ite_false]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable (D : Regular μ X T m C n) (hd : ∀ i, i < n → |d i| ≤ 2)
include D hd

theorem Regular.two_signs (k : ℕ → ℤ) (hw : ∀ z, W z = 2^p ∨ W z = -(2^p) ∨ W z = 0) :
    cost μ T (selected X k W d n) ≤ 528 * C^2 * n * (2:ℝ)^p := by
  have hh : cost μ T (selected X k W d n) ≤
      cost μ T (response X k (2^p) d n) + cost μ T (response X k (-(2^p)) d n) := by
    refine cost_union (selected_sq ..) (integrable_response ..) (integrable_response ..) fun z ↦ ?_
    unfold selected
    rcases hw z with h|h|h
    · rw [h];exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [h];exact le_add_of_nonneg_left (sq_nonneg _)
    rw [h,show response X k 0 d n z = 0 by simp [response,diff],zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hr : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  refine hh.trans ((add_le_add (D.fixed_energy hd k (w := 2^p) hr ?_)
    (D.fixed_energy hd k (w := -(2^p)) hr ?_)).trans_eq (by ring))
  · push_cast;rw [abs_of_pos (by positivity)]
  push_cast;rw [abs_neg,abs_of_pos (by positivity)]

theorem Regular.chain (k : ℕ → ℤ) (hw : ∀ z, |W z| ≤ 2^p) :
    cost μ T (selected X k W d n) ≤ 528 * C^2 * n * (2:ℝ)^p * ((p:ℝ)+1)^2 := by
  induction p generalizing W k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,one_pow,mul_one] at hw ⊢
    simpa using D.two_signs hd (W := W) (p := 0) k (fun z ↦ by
      have hh := abs_le.mp (hw z)
      simp only [pow_zero]
      omega)
  | succ p ih =>
    let r := (p:ℝ)+1
    have hr : 0 < r := by unfold r;positivity
    have he := cost_add (μ := μ) (T := T) (A := r) (selected_sq ..) (selected_sq ..)
      (moved_sq ..) (hop_identity X k W d n p)
    have hg := D.two_signs hd (W := hop W p) (p := p) k (fun z ↦ by unfold hop;split <;> simp)
    have hu := (moved_cost (μ := μ) (T := T) X k W d n p).trans
      (add_le_add (ih _ (rest_le hw)) (ih _ (rest_le hw)))
    apply le_of_mul_le_mul_left _ hr
    refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg hr.le)
      hu) (by positivity)).trans ?_)
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    unfold r
    have hh : 0 ≤ C^2 * n * 2^p * ((p:ℝ)+1) * ((p:ℝ)+2) := by positivity
    linarith

end Short

end
end
end PolynomialVisits
