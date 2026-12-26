module

public import PolynomialVisits.SieveModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative errors on intersections and on both products -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α ι : Type*} [Fintype ι] {B : ι → Finset α}
  {m : ι → ℕ} {x : α → ℝ}
variable {Ω : Type*} {A : Finset Ω} {w : Ω → ℝ} {Y : Ω → α → ℝ}
  {F δ : ℝ} {R : ι → Finset α}

def selections (B : ι → Finset α) :=
  Fintype.piFinset (fun i ↦ (B i).powerset)

theorem mem_selections : R ∈ selections B ↔ ∀ i, R i ⊆ B i := by
  simp [selections]

def monomial (R : ι → Finset α) (x : α → ℝ) := ∏ i, ∏ a ∈ R i, x a

def signs (R : ι → Finset α) (m : ι → ℕ) (b : Bool) :=
  ∏ i, coeff b (m i) (R i).card

def moment (A : Finset Ω) (w : Ω → ℝ) (Y : Ω → α → ℝ) (R : ι → Finset α) :=
  ∑ z ∈ A, w z * monomial R (Y z)

def Compare (A : Finset Ω) (w : Ω → ℝ) (Y : Ω → α → ℝ)
    (B : ι → Finset α) (m : ι → ℕ) (x : α → ℝ) (F δ : ℝ) : Prop :=
  ∀ R ∈ selections B, (∀ i, (R i).card ≤ 2*m i+1) →
    |moment A w Y R - F * monomial R x| ≤ δ * F * monomial R x

theorem signs_le (R : ι → Finset α) (m : ι → ℕ) (b : Bool) : |signs R m b| ≤ 1 := by
  rw [signs,abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ coeff_le _ _ _)

theorem signs_support (b : Bool) (h : signs R m b ≠ 0) (i : ι) :
    (R i).card ≤ 2*m i+1 := by
  by_contra! h'
  exact h (prod_eq_zero (mem_univ i) (coeff_zero _ _ _ h'))

theorem model_expansion (B : ι → Finset α) (m : ι → ℕ) (b : Bool) (x : α → ℝ) :
    allBlocks B m b x = ∑ R ∈ selections B, signs R m b * monomial R x := by
  unfold allBlocks block series
  rw [prod_univ_sum]
  exact sum_congr rfl fun R _ ↦ prod_mul_distrib

theorem envelope_expansion (B : ι → Finset α) (x : α → ℝ) :
    allEnvelope B x = ∑ R ∈ selections B, monomial R x := by
  unfold allEnvelope envelope
  simp_rw [prod_one_add]
  rw [prod_univ_sum]
  rfl

theorem weighted_expansion (A : Finset Ω) (w : Ω → ℝ) (Y : Ω → α → ℝ)
    (B : ι → Finset α) (m : ι → ℕ) (b : Bool) :
    ∑ z ∈ A, w z * allBlocks B m b (Y z) =
    ∑ R ∈ selections B, signs R m b * moment A w Y R := by
  simp_rw [model_expansion,moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem Compare.block_error (H : Compare A w Y B m x F δ)
    (hf : 0 ≤ F) (hd : 0 ≤ δ) (hx : ∀ i, ∀ p ∈ B i, 0 ≤ x p) (b : Bool) :
    |(∑ z ∈ A, w z * allBlocks B m b (Y z)) - F * allBlocks B m b x| ≤
      δ * F * allEnvelope B x := by
  rw [weighted_expansion,model_expansion,envelope_expansion,mul_sum,mul_sum,
    ←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R hR ↦ ?_)
  rw [mul_left_comm F,←mul_sub,abs_mul]
  by_cases hn : signs R m b = 0
  · rw [hn,abs_zero,zero_mul]
    exact mul_nonneg (mul_nonneg hd hf)
      (prod_nonneg fun i _ ↦ prod_nonneg fun p hp ↦ hx i p (mem_selections.mp hR i hp))
  exact (mul_le_of_le_one_left (abs_nonneg _) (signs_le _ _ _)).trans
    (H R hR (signs_support b hn))

end
end
end PolynomialVisits.Relative
