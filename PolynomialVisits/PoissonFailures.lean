module

public import PolynomialVisits.BadCarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the local discrepancies above a moving threshold -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {R : Matched P s E W} {G : WithCounts R}

theorem squared_reciprocals (hy : 0 < y) (hb : ∀ p ∈ T, y ≤ p) :
    ∑ p ∈ T, 1/(p:ℝ)^2 ≤ 2/y := by
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  let a := T.min' h
  let b := T.max' h + 1
  have ha := hb a (min'_mem _ _)
  have he : T ⊆ Ico a b :=
    fun p hp ↦ mem_Ico.mpr ⟨min'_le _ _ hp,Nat.lt_succ_of_le (le_max' _ _ hp)⟩
  have ht := sum_Ico_sub (fun n ↦ -((n:ℝ)⁻¹)) (show a ≤ b from
    (min'_le _ _ (max'_mem _ h)).trans (Nat.le_succ _))
  calc
    _ ≤ ∑ p ∈ Ico a b, 1/(p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg he (by intros; positivity)
    _ ≤ 2 * ∑ p ∈ Ico a b, (-(((p+1:ℕ):ℝ)⁻¹) - -((p:ℝ)⁻¹)) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have h₁ : (0:ℝ) < p := (hy.trans_le ha).trans_le (Nat.cast_le.mpr (mem_Ico.mp hp).1)
      have h₂ : (1:ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h₁)
      push_cast
      field_simp
      linarith
    _ ≤ _ := by
      rw [ht,div_eq_mul_inv]
      have hh := one_div_le_one_div_of_le hy ha
      rw [one_div,one_div] at hh
      linarith [show (0:ℝ) ≤ (b:ℝ)⁻¹ by positivity]

theorem linkCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) :
    0 ≤ linkCost ι C := by unfold linkCost; positivity

variable (G : WithCounts R)

theorem WithCounts.issues_total (H : RootLimit P C) (h : T ⊆ W)
    (hd : Carrier P s d) (hy : 0 < y) (hb : ∀ p ∈ T, y ≤ p) :
    prob G.law (WithCounts.issue T) ≤ linkCost ι C * ((2 + 2 * log d) / y) := by
  let F (p : ℕ) := linkCost ι C * (1/(p:ℝ)^2 + if p ∣ d then (p:ℝ)⁻¹ else 0)
  have hc := linkCost_nonneg ι H.pos
  have he (q : W) (_ : q.val ∈ T) : prob (G.sites q).plan.law rare ≤ F q := by
    have hp := R.prime _ q.2
    unfold F
    by_cases hq : q.val ∣ d
    · rw [ite_eq_left hq,mul_add]
      exact ((G.sites q).exceptional H hp).trans
        (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right hq,add_zero,←div_eq_mul_one_div]
    exact (G.sites q).regular H hp (hd.2 _ hp hq)
  refine (G.issues H h F he).trans ?_
  unfold F
  rw [←mul_sum,sum_add_distrib,←sum_filter,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (squared_reciprocals hy hb)
    (bad_primes hd.1 (fun _ hp ↦ R.prime _ (h hp)) hy hb)) hc

theorem WithCounts.issues_good (H : RootLimit P C) (h : T ⊆ W)
    (hd : Carrier P s d) (hl : 1 ≤ L) (hr : log d ≤ B * L)
    (hb : ∀ p ∈ T, L^2 ≤ p) :
    prob G.law (WithCounts.issue T) ≤ linkCost ι C * ((2 + 2*B) / L) := by
  have hl' := zero_lt_one.trans_le hl
  refine (G.issues_total H h hd (by positivity) hb).trans
    (mul_le_mul_of_nonneg_left ?_ (linkCost_nonneg ι H.pos))
  rw [div_le_div_iff₀ (by positivity) hl']
  nlinarith [mul_le_mul_of_nonneg_right hr hl'.le]

end
end
end PolynomialVisits.Valuations
