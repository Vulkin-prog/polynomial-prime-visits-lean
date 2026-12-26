module

public import PolynomialVisits.SieveExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A relative sieve with two truncations and no count of expanded terms -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α ι : Type*} [Fintype ι] {B : ι → Finset α}
  {m : ι → ℕ} {x : α → ℝ}
variable {Ω : Type*} {A : Finset Ω} {w : Ω → ℝ} {Y : Ω → α → ℝ}
  {F δ : ℝ} {R : ι → Finset α}

def survivors (A : Finset Ω) (w : Ω → ℝ) (Y : Ω → α → ℝ) (B : ι → Finset α) :=
  ∑ z ∈ A, w z * survival B (Y z)

theorem weighted_bracket (hw : ∀ z ∈ A, 0 ≤ w z)
    (hy : ∀ z ∈ A, ∀ i, ∀ p ∈ B i, Y z p ∈ Set.Icc (0:ℝ) 1) (m : ι → ℕ) :
    survivors A w Y B ≤ ∑ z ∈ A, w z * allBlocks B m false (Y z) ∧
    2 * (∑ z ∈ A, w z * allBlocks B m false (Y z)) ≤
      survivors A w Y B + ∑ z ∈ A, w z * allBlocks B m true (Y z) := by
  constructor
  · exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
      (two_products m (hy z hz)).2.1 (hw z hz)
  rw [survivors,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  rw [mul_left_comm,←mul_add]
  exact mul_le_mul_of_nonneg_left (two_products m (hy z hz)).2.2 (hw z hz)

theorem Compare.relative (H : Compare A w Y B m x F δ)
    (hf : 0 ≤ F) (hd : 0 ≤ δ) (hw : ∀ z ∈ A, 0 ≤ w z)
    (hy : ∀ z ∈ A, ∀ i, ∀ p ∈ B i, Y z p ∈ Set.Icc (0:ℝ) 1)
    (hx : ∀ i, ∀ p ∈ B i, x p ∈ Set.Icc (0:ℝ) (1/2))
    {t ε : ℝ} (ht : 0 < t) (he : ∑ i, blockTail B m x t i ≤ ε) (hs : ε ≤ 1/4) :
    |survivors A w Y B - F * survival B x| ≤
      (4 * ε + 3 * δ * exp (3 * densitySum B x)) * (F * survival B x) := by
  have ha := weighted_bracket hw hy m
  have hm := model_bounds hx m ht he hs
  have hm₀ := two_products m (fun i p hp ↦ half_le_one (hx i p hp))
  have hm₁ := mul_le_mul_of_nonneg_left hm.1 hf
  have hm₂ := mul_le_mul_of_nonneg_left hm.2 hf
  have hm₃ := mul_le_mul_of_nonneg_left hm₀.2.2 hf
  have hc (b) := abs_le.mp ((H.block_error hf hd (fun i p hp ↦ (hx i p hp).1) b).trans
    (mul_le_mul_of_nonneg_left (allEnvelope_relative hx) (mul_nonneg hd hf)))
  have ht₀ := mul_nonneg (mul_nonneg hd hf)
    (mul_nonneg (exp_pos (3 * densitySum B x)).le hm₀.1)
  rw [abs_le]
  constructor
  · linarith only [ha.2,hm₁,hm₂,(hc false).1,(hc true).2]
  · linarith only [ha.1,hm₂,hm₃,(hc false).2,ht₀,hm₁]

end
end
end PolynomialVisits.Relative
