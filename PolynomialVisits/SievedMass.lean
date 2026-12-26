module

public import PolynomialVisits.NormBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds for finite Euler products by successive removal -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {A : Type*} [CommMonoidWithZero A] [IsCancelMulZero A] {N : A →*₀ ℕ}
  {S T : Finset A} {p a : A} {n : ℕ}

def sift (S T : Finset A) := S.filter fun a ↦ ∀ q ∈ T, ¬q ∣ a

theorem Ball.removed (h : Ball N n S) (T : Finset A) (hp : p ≠ 0) :
    (1-w N p) * W N (sift S T) ≤ W N (sift S (insert p T)) := by
  let V := sift S T
  have he : sift S (insert p T) = V.filter (fun a ↦ ¬ p ∣ a) := by
    ext a
    simp [sift,V,and_left_comm,and_comm]
  have hs : V.filter (fun a ↦ p ∣ a) ⊆ V.image (p * ·) := by
    intro x hx
    obtain ⟨hy,a,rfl⟩ := mem_filter.mp hx
    obtain ⟨hz,hw⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨h.down hz, fun q hq hqa ↦
      hw q hq (dvd_mul_of_dvd_right hqa p)⟩,rfl⟩
  have h₁ := W_mono N hs
  rw [W_mul _ _ hp] at h₁
  have h₂ : W N (V.filter (fun a ↦ p ∣ a)) + W N (V.filter (fun a ↦ ¬p ∣ a)) =
      W N V := sum_filter_add_sum_filter_not V (fun a ↦ p ∣ a) (w N)
  rw [he]
  change (1-w N p) * W N V ≤ _
  linarith

omit [IsCancelMulZero A] in
theorem w_le_half (hp : 1 < N p) : w N p ≤ 1 / 2 := by
  have ht : (2:ℝ) ≤ N p := by exact_mod_cast hp
  rw [w,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ht

theorem Ball.sift_lower (h : Ball N n S) (hT : ∀ p ∈ T, 1 < N p) :
    (∏ p ∈ T, (1 - w N p)) * W N S ≤ W N (sift S T) := by
  induction T using Finset.induction_on with
  | empty => simp [sift]
  | @insert p T hp ih =>
    have h₁ := hT p (mem_insert_self _ _)
    have h₂ : p ≠ 0 := by intro e; simp [e] at h₁
    rw [prod_insert hp,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih fun q hq ↦
      hT q (mem_insert_of_mem hq)) ?_) (h.removed T h₂)
    linarith [w_le_half h₁]

theorem Ball.avoided (h : Ball N n S) (hT : ∀ p ∈ T, 1 < N p)
    (he : ∀ a ∈ S, a ≠ 1 → ∃ p ∈ T, p ∣ a) :
    (∏ p ∈ T, (1 - w N p)) * W N S ≤ 1 := by
  have hs : sift S T ⊆ {1} := by
    intro a ha
    obtain ⟨ha',hx⟩ := mem_filter.mp ha
    rw [mem_singleton]
    by_contra hn
    obtain ⟨p,hp,hd⟩ := he a ha' hn
    exact hx p hp hd
  refine (h.sift_lower hT).trans ((W_mono _ hs).trans ?_)
  simp [W,w]

end
end
end PolynomialVisits.IdealSums
