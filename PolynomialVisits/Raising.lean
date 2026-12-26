module

public import PolynomialVisits.Expansion
import Mathlib.Tactic.Ring

/-! # The Poisson raising relation in several coordinates -/

namespace PolynomialVisits
open Real Finset
open scoped NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [DecidableEq ι] {t : ι → ℝ≥0}

/-- Increase one coordinate of a count or multi-index. -/
def bump (a : ι) (x : ι → ℕ) := x + Pi.single a 1

@[simp] theorem bump_same (a : ι) (x : ι → ℕ) : bump a x a = x a + 1 := by
  simp [bump]

theorem bump_other {a b : ι} (h : b ≠ a) (x : ι → ℕ) : bump a x b = x b := by
  simp [bump, Pi.single_eq_of_ne h]

theorem bump_injective (a : ι) : Function.Injective (bump a) :=
  fun _ _ he ↦ add_right_cancel he

variable [Fintype ι]

theorem weight_bump (a : ι) (x : ι → ℕ) :
    poissonWeight t (bump a x) * ((x a : ℝ)+1) = t a * poissonWeight t x := by
  unfold poissonWeight
  rw [← mul_prod_erase _ (fun b ↦ mass (t b) (bump a x b)) (mem_univ a),
    ← mul_prod_erase _ (fun b ↦ mass (t b) (x b)) (mem_univ a),
    bump_same, mul_right_comm, mass_succ, mul_assoc]
  congr 2
  exact prod_congr rfl fun b hb ↦ by rw [bump_other (mem_erase.mp hb).1]

/-- Raising factor from equation (raise). -/
def raiseFactor (t : ι → ℝ≥0) (a : ι) (α : ι → ℕ) : ℝ :=
  √(((α a : ℝ)+1) / (t a : ℝ))

private theorem weightedPoly_split (t : ι → ℝ≥0) (a : ι) (α x : ι → ℕ) :
    weightedPoly t α x =
    ((mass (t a) (x a) * charlier (t a) (α a) (x a) : ℝ) : ℂ) *
      (↑(∏ b ∈ univ.erase a, mass (t b) (x b) * charlier (t b) (α b) (x b)) : ℂ) := by
  unfold weightedPoly poissonWeight charlierProd
  rw [← prod_mul_distrib, ← Complex.ofReal_mul, ← mul_prod_erase _ _ (mem_univ a)]

/-- Backward difference at `x + e_a` in terms of the next degree. -/
theorem weightedPoly_bump (a : ι) (ht : 0 < (t a : ℝ)) (α x : ι → ℕ) :
    weightedPoly t α x - weightedPoly t α (bump a x) =
      (raiseFactor t a α : ℂ) * weightedPoly t (bump a α) (bump a x) := by
  rw [weightedPoly_split t a, weightedPoly_split t a α (bump a x),
    weightedPoly_split t a (bump a α), bump_same, bump_same]
  have he : ∀ γ δ : ι → ℕ, (∀ b, b ≠ a → γ b = α b) → (∀ b, b ≠ a → δ b = x b) →
      (∏ b ∈ univ.erase a, mass (t b) (δ b) * charlier (t b) (γ b) (δ b)) =
      (∏ b ∈ univ.erase a, mass (t b) (x b) * charlier (t b) (α b) (x b)) := by
    refine fun _ _ h1 h2 ↦ prod_congr rfl fun b hb ↦ ?_
    have hb' := (mem_erase.mp hb).1
    rw [h1 b hb', h2 b hb']
  rw [he α (bump a x) (fun _ _ ↦ rfl) (fun _ h ↦ bump_other h _),
    he (bump a α) (bump a x) (fun _ h ↦ bump_other h _) (fun _ h ↦ bump_other h _),
    ← sub_mul, ← Complex.ofReal_sub, ← mul_assoc, ← Complex.ofReal_mul]
  have hm := mass_raise ht (α a) (x a + 1) (by omega)
  rw [Nat.add_sub_cancel] at hm
  rw [hm, raiseFactor, Complex.ofReal_mul, Complex.ofReal_mul]

theorem synthesis_bump (a : ι) (ht : 0 < (t a : ℝ)) (s : Finset (ι → ℕ))
    (c : (ι → ℕ) → ℂ) (x : ι → ℕ) :
    synthesis t c s x - synthesis t c s (bump a x) =
      ∑ α ∈ s, (c α * (raiseFactor t a α : ℂ)) * weightedPoly t (bump a α) (bump a x) := by
  rw [synthesis, synthesis, ← sum_sub_distrib]
  exact sum_congr rfl fun α _ ↦ by rw [← mul_sub, weightedPoly_bump a ht, mul_assoc]

end
end
end PolynomialVisits
