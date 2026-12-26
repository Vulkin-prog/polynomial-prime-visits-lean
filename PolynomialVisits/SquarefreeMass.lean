module

public import PolynomialVisits.NormBalls
public import Mathlib.Algebra.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Squarefree products and their first logarithmic moment -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {A : Type*} [CommMonoidWithZero A] [IsCancelMulZero A] {N : A →*₀ ℕ}
  {S T : Finset A} {p a : A} {n : ℕ}

def L (N : A →*₀ ℕ) (S : Finset A) := ∑ a ∈ S, log (N a) * w N a

theorem L_mul (hp : 0 < N p) (hS : ∀ a ∈ S, 0 < N a) :
    L N (S.image (p * ·)) = w N p * (L N S + log (N p) * W N S) := by
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  rw [L,sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hn h),L,W,mul_sum,←sum_add_distrib,
    mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [w_mul,map_mul,Nat.cast_mul,log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (hS a ha).ne')]
  ring

structure DistinctPrimes (N : A →*₀ ℕ) (S : Finset A) : Prop where
  prime : ∀ p ∈ S, Prime p
  norm : ∀ p ∈ S, 1 < N p
  unique : ∀ p ∈ S, ∀ q ∈ S, p ∣ q → p = q

theorem DistinctPrimes.squarefree (h : DistinctPrimes N S) (ht : T ⊆ S) :
    ∃ V : Finset A, (∀ a ∈ V, 0 < N a) ∧ (∀ a ∈ V, ∀ q ∈ S, q ∣ a → q ∈ T) ∧
      W N V = ∏ p ∈ T, (1 + w N p) ∧ L N V ≤ L N T * W N V := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{1},by simp,?_,by simp [W,w],by simp [L]⟩
    intro a ha q hq hqa
    rw [mem_singleton.mp ha] at hqa
    exact ((h.prime q hq).not_dvd_one hqa).elim
  | @insert p T hp ih =>
    have hps := ht (mem_insert_self _ _)
    have h₀ := (h.prime p hps).ne_zero
    have h₁ := (show 0 < N p from Nat.zero_lt_of_lt (h.norm p hps))
    obtain ⟨V,hV,hu,hw,hl⟩ := ih (fun q hq ↦ ht (mem_insert_of_mem hq))
    have hd : Disjoint V (V.image (p * ·)) := by
      refine disjoint_left.mpr ?_
      intro a ha hpa
      obtain ⟨b,_,rfl⟩ := mem_image.mp hpa
      exact hp (hu _ ha p hps (dvd_mul_right _ _))
    refine ⟨V ∪ V.image (p * ·), ?_,?_,?_,?_⟩
    · intro a ha
      rcases mem_union.mp ha with hx|hx
      · exact hV a hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      rw [map_mul]
      exact Nat.mul_pos h₁ (hV b hb)
    · intro a ha q hq hqa
      rcases mem_union.mp ha with hx|hx
      · exact mem_insert_of_mem (hu a hx q hq hqa)
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      rcases (h.prime q hq).dvd_or_dvd hqa with hdv|hdv
      · exact mem_insert.mpr (.inl (h.unique q hq p hps hdv))
      · exact mem_insert_of_mem (hu _ hb q hq hdv)
    · rw [W_union _ hd,W_mul _ _ h₀,hw,prod_insert hp]
      ring
    · have hL : L N (insert p T) = log (N p) * w N p + L N T := sum_insert hp
      have hU : L N (V ∪ V.image (p * ·)) = L N V + L N (V.image (p * ·)) :=
        sum_union hd
      rw [hU,L_mul h₁ hV,W_union _ hd,W_mul _ _ h₀,hL]
      have hw₀ := w_nonneg N p
      have hw₁ : 0 ≤ W N V := sum_nonneg fun a _ ↦ w_nonneg N a
      have hn := log_natCast_nonneg (N p)
      linarith only [hl,mul_le_mul_of_nonneg_left hl hw₀,
        mul_nonneg (mul_nonneg hn (sq_nonneg (w N p))) hw₁]

theorem DistinctPrimes.trim (h : DistinctPrimes N S)
    (ht : Ball N n T) (hn : 1 < n) (hl : 2 * L N S ≤ log n) :
    (∏ p ∈ S, (1 + w N p)) ≤ 2 * W N T := by
  obtain ⟨V,hV,_,hw,h₁⟩ := h.squarefree Subset.rfl
  have hn' := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have he : log n * W N V ≤ L N V + log n * W N T := by
    let U := V.filter (fun a ↦ N a ≤ n)
    have hu : U ⊆ T := fun a ha ↦ (ht.mem a).mpr
      ⟨hV _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    refine le_trans (b := L N V + log n * W N U) ?_
      (add_le_add_right (mul_le_mul_of_nonneg_left (W_mono _ hu) hn'.le) _)
    change log n * (∑ a ∈ V, w N a) ≤ _ + log n * ∑ a ∈ V.filter _, w N a
    rw [L,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun a ha ↦ ?_
    have hw' := w_nonneg N a
    split_ifs with hna
    · exact le_add_of_nonneg_left (mul_nonneg (log_natCast_nonneg _) hw')
    rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right
      (log_le_log (by positivity) (by exact_mod_cast (not_le.mp hna).le)) hw'
  rw [← hw]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [he,h₁,mul_le_mul_of_nonneg_right hl
    (show 0 ≤ W N V from sum_nonneg fun a _ ↦ w_nonneg N a)]

end
end
end PolynomialVisits.IdealSums
