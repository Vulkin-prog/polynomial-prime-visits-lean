module

public import PolynomialVisits.BlockSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform thresholds and bounds shared by all blocks -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)

def ceiling (P : ∀ i, J i → ℤ[X]) := 1 + ∑ i, slopeCeiling (P i)
def allowance (P : ∀ i, J i → ℤ[X]) (c : Constants I) :=
  ∑ i, (|c.rates i| + slopeCeiling (P i))

def moment (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B : ℝ) :=
  ∏ i, momentCost (J i) (c.roots i) σ B

def errors (J : I → Type*) [∀ i, Fintype (J i)] (c : Constants I) (σ B A : ℝ) :=
  ∑ i, shiftCost (J i) (c.roots i) σ B (max (c.carriers i) A)

def start (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :=
  max 64 (max ⌈2*allowance P c⌉₊ ⌈8*moment J c σ B⌉₊)

def stride (P : ∀ i, J i → ℤ[X]) (c : Constants I) := ⌈1+3*allowance P c⌉₊

theorem ceiling_ge (P : ∀ i, J i → ℤ[X]) : 1 ≤ ceiling P :=
  le_add_of_nonneg_right (sum_nonneg fun i _ ↦ zero_le_one.trans (one_le_ceiling (P i)))

theorem ceiling_le (P : ∀ i, J i → ℤ[X]) (i : I) : slopeCeiling (P i) ≤ ceiling P :=
  (single_le_sum (f := fun j ↦ slopeCeiling (P j)) (fun _ _ ↦
    zero_le_one.trans (one_le_ceiling _)) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem allowance_nonneg (P : ∀ i, J i → ℤ[X]) (c : Constants I) : 0 ≤ allowance P c :=
  sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_ceiling _))

theorem allowance_le (P : ∀ i, J i → ℤ[X]) (c : Constants I) (i : I) :
    c.rates i + slopeCeiling (P i) ≤ allowance P c :=
  le_trans (add_le_add_left (le_abs_self (c.rates i)) _)
    (single_le_sum (f := fun j ↦ |c.rates j| + slopeCeiling (P j))
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_ceiling _))) (mem_univ i))

theorem long_start (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) :
    64 ≤ start P c σ B := le_max_left ..

theorem start_rate (P : ∀ i, J i → ℤ[X]) (c : Constants I) (σ B : ℝ) (i : I) :
    2 * (c.rates i + slopeCeiling (P i)) ≤ (start P c σ B:ℝ) :=
  (mul_le_mul_of_nonneg_left (allowance_le P c i) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left ..).trans (le_max_right ..))))

theorem stride_rate (P : ∀ i, J i → ℤ[X]) (c : Constants I) (i : I) :
    1+3*(c.rates i + slopeCeiling (P i)) ≤ (stride P c:ℝ) :=
  le_trans (by linarith [allowance_le P c i] :
    1+3*(c.rates i + slopeCeiling (P i)) ≤ 1+3*allowance P c) (Nat.le_ceil _)

include D in
omit [Fintype I] in
theorem Prepared.carrier (A : ℝ) (i : I) :
    ∃ d : ℕ, Carrier (P i) (s i) d ∧ log d ≤ max (c.carriers i) A * L ∧
      ∀ t, goodTime (P i) (s i) A L t → relevant d (max (c.carriers i) A) L t := by
  by_cases h : ∃ d, Carrier (P i) (s i) d ∧ log d ≤ A
  · obtain ⟨d,hd,hd'⟩ := h
    have hh := hd'.trans (le_max_right (c.carriers i) A)
    exact ⟨d,hd,hh.trans (le_mul_of_one_le_right
      ((D.constants i).trans (le_max_left ..)) D.length),fun _ _ ↦ Or.inr hh⟩
  obtain ⟨d,hd,hd'⟩ := (D.data i).carrier
  exact ⟨d,hd,hd'.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (zero_le_one.trans D.length)),fun _ he ↦ Or.inl (Or.resolve_right he h)⟩

end
end
end PolynomialVisits.Blocks
