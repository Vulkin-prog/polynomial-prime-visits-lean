module

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic bounds from linear growth of norm balls -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {A : Type*} [CommMonoidWithZero A] {N : A →*₀ ℕ}
  {S T : Finset A} {p a : A} {n : ℕ}

def w (N : A →*₀ ℕ) (a : A) := (N a : ℝ)⁻¹

def W (N : A →*₀ ℕ) (S : Finset A) := ∑ a ∈ S, w N a

theorem w_nonneg (N : A →*₀ ℕ) (a : A) : 0 ≤ w N a := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem w_mul (N : A →*₀ ℕ) (p a : A) : w N (p*a) = w N p * w N a := by
  simp [w,mul_comm]

theorem W_mono (N : A →*₀ ℕ) (h : S ⊆ T) : W N S ≤ W N T :=
  sum_le_sum_of_subset_of_nonneg h (fun a _ _ ↦ w_nonneg N a)

theorem W_union (N : A →*₀ ℕ) (h : Disjoint S T) :
    W N (S ∪ T) = W N S + W N T := sum_union h

theorem W_mul [IsCancelMulZero A] (N : A →*₀ ℕ) (S : Finset A) (hp : p ≠ 0) :
    W N (S.image (p * ·)) = w N p * W N S := by
  rw [W,sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp h), W, mul_sum]
  exact sum_congr rfl fun a _ ↦ w_mul _ _ _

structure Ball (N : A →*₀ ℕ) (n : ℕ) (S : Finset A) : Prop where
  mem : ∀ a, a ∈ S ↔ 0 < N a ∧ N a ≤ n

theorem Ball.down (h : Ball N n S) (hx : p * a ∈ S) : a ∈ S := by
  rw [h.mem, map_mul] at hx
  have hp : 0 < N p := Nat.pos_of_ne_zero (left_ne_zero_of_mul hx.1.ne')
  have ha : 0 < N a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hx.1.ne')
  exact (h.mem a).mpr ⟨ha,le_trans (Nat.le_mul_of_pos_left _ hp) hx.2⟩

theorem Ball.step (h : Ball N n S) (g : Ball N (n+1) T) :
    W N T = W N S + (T.card - (S.card:ℝ)) / ((n:ℝ)+1) := by
  have hs : S ⊆ T := fun a ha ↦ (g.mem _).mpr ⟨((h.mem _).mp ha).1,
    Nat.le_succ_of_le ((h.mem _).mp ha).2⟩
  have he : W N (T \ S) = ((T.card:ℝ) - S.card) / ((n:ℝ)+1) := by
    have hu : W N (T \ S) = ∑ _ ∈ T \ S, ((n:ℝ)+1)⁻¹ := by
      refine sum_congr rfl ?_
      intro a ha
      have hat := (g.mem _).mp (Finset.mem_sdiff.mp ha).1
      have has := (h.mem a).not.mp (Finset.mem_sdiff.mp ha).2
      have hh : N a = n+1 := by omega
      simp [w,hh]
    rw [hu,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
      div_eq_mul_inv]
  rw [← he, ← W_union N disjoint_sdiff_self_right, union_sdiff_of_subset hs]

def abel (f : ℕ → ℝ) (n : ℕ) :=
  f n / (n+1:ℝ) + ∑ i ∈ range n, f (i+1) * ((i+1:ℝ)⁻¹ - (i+2:ℝ)⁻¹)

theorem abel_succ (f : ℕ → ℝ) (n : ℕ) :
    abel f (n+1) = abel f n + (f (n+1) - f n) / (n+1:ℝ) := by
  rw [abel,abel,sum_range_succ,Nat.cast_succ,add_assoc (n:ℝ) 1 1,one_add_one_eq_two]
  ring

theorem abel_mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    abel f n ≤ abel g n := by
  unfold abel
  refine add_le_add (div_le_div_of_nonneg_right (h n) (by positivity))
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h _) ?_)
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))

theorem abel_linear (c : ℝ) (n : ℕ) :
    abel (fun k ↦ c * k) n = c * (harmonic n:ℝ) := by
  induction n with
  | zero => simp [abel,harmonic]
  | succ n ih =>
    rw [abel_succ,ih,harmonic_succ]
    push_cast
    ring

theorem Ball.abel_eq {B : ℕ → Finset A} (h : ∀ n, Ball N n (B n)) (n : ℕ) :
    abel (fun k ↦ ((B k).card:ℝ)) n = W N (B n) := by
  induction n with
  | zero =>
    have hz : B 0 = ∅ := by ext a; simp [(h 0).mem]; omega
    simp [abel,hz,W]
  | succ n ih =>
    rw [abel_succ,ih,(h n).step (h (n+1))]

theorem Ball.compare {B : ℕ → Finset A} (h : ∀ n, Ball N n (B n)) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hB : ∀ n, c * n ≤ ((B n).card:ℝ) ∧ ((B n).card:ℝ) ≤ C * n) (n : ℕ) :
    c * log ↑(n+1) ≤ W N (B n) ∧ W N (B n) ≤ C * (1 + log n) := by
  rw [← Ball.abel_eq h]
  constructor
  · apply (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic n) hc).trans
    rw [← abel_linear]
    exact abel_mono _ (fun n ↦ (hB n).1)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hC)
    rw [← abel_linear]
    exact abel_mono _ (fun n ↦ (hB n).2)

end
end
end PolynomialVisits.IdealSums
