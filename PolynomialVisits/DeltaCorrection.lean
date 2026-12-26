module

public import PolynomialVisits.TangentLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two ordinary differences as one translated remainder -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {R δ C D : ℝ} {a i : ι} {x w : ι → ℤ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

theorem correction_step (t : ι → ℝ≥0) (a : ι) (x : ι → ℤ) :
    correction t (fun i ↦ (stepAt a i:ℂ)) x = delta a (qC t) x := by
  rw [correction,sum_eq_single a]
  · simp [stepAt]
  · intro b _ h
    simp [stepAt,h]
  · simp

theorem two_steps (t : ι → ℝ≥0) (i a : ι) :
    delta i (delta a (qC t)) = remainder t (stepAt i + stepAt a) := by
  funext x
  have hc : correction t (fun b ↦ (↑((stepAt i + stepAt a) b):ℂ)) x =
      delta i (qC t) x + delta a (qC t) x := by
    rw [← correction_step,← correction_step t a]
    simp only [correction,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
  rw [remainder,hc,← sub_sub]
  unfold delta stepAt
  ring_nf

theorem length_two_steps (i a : ι) : length₁ (stepAt i + stepAt a) ≤ 2 := by
  have h := sum_le_sum (s := univ) (fun b _ ↦ Int.natAbs_add_le (stepAt i b) (stepAt a b))
  rw [sum_add_distrib] at h
  change _ ≤ length₁ (stepAt i) + length₁ (stepAt a) at h
  rw [step_length,step_length] at h
  exact h

def pairPrice (δ : ℝ) :=
  3 * 8 ^ (2:ℕ) * ((8 * (1 / (4 * δ)) + 24) * (1 / (4 * δ)))

theorem pair_cost (hδ : 0 < δ) (hj : 0 < (j:ℝ))
    (hs : ∀ a, 4 * (δ*j) ≤ (t a:ℝ)) (hl : 2 ≤ δ*j) (i a : ι) :
    errorSq (box t (δ*j)) (qMass t) (delta i (delta a (qC t))) ≤
      pairPrice δ * (1 / (j:ℝ)^2) := by
  have hv := length_two_steps i a
  have hh : (length₁ (stepAt i + stepAt a) : ℝ) ≤ δ*j :=
    (show (length₁ (stepAt i + stepAt a) : ℝ) ≤ 2 by exact_mod_cast hv).trans hl
  rw [two_steps]
  refine (second_order hδ hj hs hh).trans ?_
  have h8 : (8:ℝ)^length₁ (stepAt i + stepAt a) ≤ 8^2 :=
    pow_le_pow_right₀ (by norm_num) hv
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans_eq ?_
  unfold pairPrice
  ring_nf

omit [DecidableEq ι] in
theorem errorSq_sum {X : Type*} (T : Finset X) {p : X → ℝ} (hp : ∀ x ∈ T, 0 ≤ p x)
    (u : ι → X → ℂ) :
    errorSq T p (fun x ↦ ∑ i, u i x) ≤ Fintype.card ι * ∑ i, errorSq T p (u i) := by
  unfold errorSq
  rw [sum_comm (s := univ),mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [← sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hp x hx)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ)) (fun i ↦ ‖u i x‖)

def correctionPrice (d : ℕ) (C δ : ℝ) := d * (d * (C^2 * pairPrice δ))

theorem delta_correction_cost {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ C)
    (hδ : 0 < δ) (hj : 0 < (j:ℝ)) (hs : ∀ a, 4 * (δ*j) ≤ (t a:ℝ))
    (hl : 2 ≤ δ*j) (i : ι) :
    errorSq (box t (δ*j)) (qMass t) (delta i (correction t v)) ≤
      correctionPrice (Fintype.card ι) C δ * (1 / (j:ℝ)^2) := by
  have he : delta i (correction t v) =
      fun x ↦ ∑ a, v a * delta i (delta a (qC t)) x := by
    funext x
    simp only [delta,correction,mul_sub,sum_sub_distrib]
  rw [he]
  refine (errorSq_sum _ (fun x _ ↦ qMass_nonneg t x)
    (fun a x ↦ v a * delta i (delta a (qC t)) x)).trans ?_
  have h (a : ι) (_ : a ∈ (univ : Finset ι)) :
      errorSq (box t (δ*j)) (qMass t) (fun x ↦ v a * delta i (delta a (qC t)) x) ≤
      C^2 * (pairPrice δ * (1 / (j:ℝ)^2)) := by
    rw [errorSq_scale]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv a) _) (pair_cost hδ hj hs hl i a)
      (qError_nonneg _ _ _) (sq_nonneg _)
  have hc := sum_le_sum h
  rw [sum_const,card_univ,nsmul_eq_mul] at hc
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
  unfold correctionPrice
  ring_nf

end
end
end PolynomialVisits
