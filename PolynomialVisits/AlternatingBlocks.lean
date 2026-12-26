module

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bonferroni inequalities for fractional local factors -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α : Type*} {S T : Finset α} {x : α → ℝ} {a : α} {m n : ℕ}

def avoid (S : Finset α) (x : α → ℝ) := ∏ p ∈ S, (1-x p)

def signTo (n k : ℕ) : ℝ := if k ≤ n then (-1:ℝ)^k else 0

def series (S : Finset α) (x : α → ℝ) (c : ℕ → ℝ) :=
  ∑ T ∈ S.powerset, c T.card * ∏ p ∈ T, x p

def trunc (S : Finset α) (x : α → ℝ) (n : ℕ) := series S x (signTo n)

def exactTerm (S : Finset α) (x : α → ℝ) (n : ℕ) :=
  series S x (fun k ↦ if k = n then 1 else 0)

theorem series_insert (ha : a ∉ S) (x : α → ℝ) (c : ℕ → ℝ) :
    series (insert a S) x c = series S x c + x a * series S x (fun k ↦ c (k+1)) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro T ht hu
    obtain ⟨U,_,rfl⟩ := mem_image.mp hu
    exact ha (mem_powerset.mp ht (mem_insert_self _ _))
  have hi : Set.InjOn (insert a) (↑S.powerset : Set (Finset α)) := by
    intro T ht U hu he
    have h₁ : a ∉ T := fun h ↦ ha (mem_powerset.mp ht h)
    have h₂ : a ∉ U := fun h ↦ ha (mem_powerset.mp hu h)
    simpa [h₁,h₂] using congrArg (fun V : Finset α ↦ V.erase a) he
  rw [series,powerset_insert,sum_union hd,sum_image hi,series,series,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun T ht ↦ ?_)
  have h₁ : a ∉ T := fun h ↦ ha (mem_powerset.mp ht h)
  rw [card_insert_of_notMem h₁,prod_insert h₁]
  ring

theorem trunc_insert (ha : a ∉ S) (x : α → ℝ) (n : ℕ) :
    trunc (insert a S) x (n+1) = trunc S x (n+1) - x a * trunc S x n := by
  have he (k : ℕ) : signTo (n+1) (k+1) = -signTo n k := by
    simp [signTo,pow_succ]; split <;> simp
  rw [trunc,series_insert ha]
  simp only [he,series,neg_mul,sum_neg_distrib,trunc]
  ring

theorem trunc_zero (S : Finset α) (x : α → ℝ) : trunc S x 0 = 1 := by
  unfold trunc series
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [signTo]
  · intro T _ ht
    simp [signTo,ht]

theorem avoid_bounds (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ avoid S x ∧ avoid S x ≤ 1 :=
  ⟨prod_nonneg fun a ha ↦ sub_nonneg.mpr (hx a ha).2,
    Finset.prod_le_one₀ (fun a ha ↦ sub_nonneg.mpr (hx a ha).2)
      (fun a ha ↦ sub_le_self _ (hx a ha).1)⟩

theorem alternating (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ (-1:ℝ)^n * (trunc S x n - avoid S x) := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp [avoid,trunc,series,signTo]
  | @insert a S ha ih =>
    have h₁ := (hx a (mem_insert_self _ _)).1
    have h₂ := fun b hb ↦ hx b (mem_insert_of_mem (s := S) hb)
    cases n with
    | zero =>
      rw [trunc_zero,pow_zero,one_mul]
      exact sub_nonneg.mpr (avoid_bounds hx).2
    | succ n =>
      have he : avoid (insert a S) x = (1-x a)*avoid S x := prod_insert ha
      rw [trunc_insert ha,he]
      have h₃ := add_nonneg (ih h₂ (n+1)) (mul_nonneg h₁ (ih h₂ n))
      rw [pow_succ] at h₃ ⊢
      linarith only [h₃]

theorem trunc_gap (S : Finset α) (x : α → ℝ) (m : ℕ) :
    trunc S x (2*m) - exactTerm S x (2*m+1) = trunc S x (2*m+1) := by
  rw [trunc,exactTerm,trunc,series,series,series,←sum_sub_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [←sub_mul]
  congr 1
  unfold signTo
  rcases lt_trichotomy T.card (2*m+1) with ht|ht|ht
  · rw [ite_eq_left (show T.card ≤ 2*m by omega),ite_eq_right ht.ne,ite_eq_left ht.le,sub_zero]
  · rw [ht,ite_eq_right (by omega : ¬2*m+1 ≤ 2*m),ite_eq_left rfl,ite_eq_left le_rfl,pow_succ,
      pow_mul]
    norm_num
  · rw [ite_eq_right (show ¬T.card ≤ 2*m by omega),ite_eq_right ht.ne',ite_eq_right ht.not_ge,sub_zero]

theorem even_bounds (hx : ∀ a ∈ S, x a ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    avoid S x ≤ trunc S x (2*m) ∧ trunc S x (2*m) ≤ avoid S x + exactTerm S x (2*m+1) := by
  have he := alternating hx (2*m)
  have ho := alternating hx (2*m+1)
  rw [pow_mul] at he
  rw [pow_succ,pow_mul,←trunc_gap] at ho
  norm_num at he ho
  constructor <;> linarith

def coeff (b : Bool) (m k : ℕ) := signTo (2*m) k + if b ∧ k = 2*m+1 then (1:ℝ) else 0

def block (S : Finset α) (x : α → ℝ) (m : ℕ) (b : Bool) := series S x (coeff b m)

theorem coeff_le (b : Bool) (m k : ℕ) : |coeff b m k| ≤ 1 := by
  by_cases hk : k ≤ 2*m
  · simp [coeff,signTo,hk,show k ≠ 2*m+1 by omega]
  simp [coeff,signTo,hk]
  split <;> norm_num

theorem coeff_zero (b : Bool) (m k : ℕ) (h : 2*m+1 < k) : coeff b m k = 0 := by
  simp [coeff,signTo,h.ne',show ¬ k ≤ 2*m by omega]

theorem block_false (S : Finset α) (x : α → ℝ) (m : ℕ) :
    block S x m false = trunc S x (2*m) := by simp [block,coeff,trunc,series]

theorem block_true (S : Finset α) (x : α → ℝ) (m : ℕ) :
    block S x m true = trunc S x (2*m) + exactTerm S x (2*m+1) := by
  simp only [block,trunc,exactTerm,series,coeff,true_and,add_mul,sum_add_distrib]

end
end
end PolynomialVisits.Relative
