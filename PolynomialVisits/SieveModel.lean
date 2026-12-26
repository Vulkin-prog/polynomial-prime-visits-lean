module

public import PolynomialVisits.BlockCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplying relative block errors in the independent model -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α ι : Type*} [Fintype ι] {B : ι → Finset α}
  {m : ι → ℕ} {x : α → ℝ}

def allEnvelope (B : ι → Finset α) (x : α → ℝ) :=
  ∏ i, envelope (B i) x

def densitySum (B : ι → Finset α) (x : α → ℝ) := ∑ i, ∑ p ∈ B i, x p

def blockTail (B : ι → Finset α) (m : ι → ℕ) (x : α → ℝ) (t : ℝ) (i : ι) :=
  exp ((t+2) * (∑ p ∈ B i, x p) - (↑(2*m i+1):ℝ)*log t)

theorem half_le_one {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) (1/2)) :
    a ∈ Set.Icc (0:ℝ) 1 := ⟨h.1,h.2.trans (by norm_num)⟩

variable (hx : ∀ i, ∀ p ∈ B i, x p ∈ Set.Icc (0:ℝ) (1/2))
include hx

theorem allEnvelope_relative :
    allEnvelope B x ≤ exp (3 * densitySum B x) * survival B x := by
  rw [densitySum,mul_sum,exp_sum,survival,←prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ ↦ prod_nonneg fun p hp ↦
    add_nonneg zero_le_one (hx i p hp).1) (fun i _ ↦ envelope_relative (hx i))

theorem allBlocks_relative (m : ι → ℕ) {t : ℝ} (ht : 0 < t) :
    allBlocks B m true x ≤ exp (2 * ∑ i, blockTail B m x t i) * survival B x := by
  rw [mul_sum,exp_sum,survival,←prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    have hu := even_bounds (fun p hp ↦ half_le_one (hx i p hp)) (m i)
    rw [block_true]
    linarith [(avoid_pos (hx i))]
  · intro i _
    have hu := even_bounds (fun p hp ↦ half_le_one (hx i p hp)) (m i)
    have he : exactTerm (B i) x (2*m i+1) ≤ blockTail B m x t i * avoid (B i) x :=
      term_relative (hx i) ht _
    rw [block_true]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (avoid_pos (hx i)).le)
    linarith only [hu.2,he]

theorem model_bounds (m : ι → ℕ) {t ε : ℝ} (ht : 0 < t)
    (he : ∑ i, blockTail B m x t i ≤ ε) (hs : ε ≤ 1/4) :
    survival B x ≤ allBlocks B m false x ∧
    allBlocks B m true x ≤ (1+4*ε) * survival B x := by
  have hh := two_products m (fun i p hp ↦ half_le_one (hx i p hp))
  have h₀ : 0 ≤ ε := (sum_nonneg fun i _ ↦ (exp_pos _).le).trans he
  refine ⟨hh.2.1,(allBlocks_relative hx m ht).trans (mul_le_mul_of_nonneg_right ?_ hh.1)⟩
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he zero_le_two)).trans ?_
  refine (exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end
end
end PolynomialVisits.Relative
