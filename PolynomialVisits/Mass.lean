module

public import PolynomialVisits.Generating
public import PolynomialVisits.PoissonShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson mass, self-duality and the raising identity -/

namespace PolynomialVisits
open Real ProbabilityTheory
open scoped NNReal

@[expose] public section
noncomputable section

/-- Scalar Poisson weight. -/
def mass (t : ℝ) (x : ℕ) : ℝ := exp (-t) * t ^ x / x.factorial

theorem mass_pos {t : ℝ} (ht : 0 < t) (x : ℕ) : 0 < mass t x := by
  unfold mass
  positivity

theorem mass_succ (t : ℝ) (x : ℕ) : mass t (x+1) * (x+1 : ℝ) = t * mass t x := by
  unfold mass
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem monic_symm (t : ℝ) (k x : ℕ) :
    (-t)^x * monic t k x = (-t)^k * monic t x k := by
  induction x generalizing k with
  | zero => simp [monic_at_zero]
  | succ x ih =>
    cases k with
    | zero => simp [monic_at_zero]
    | succ k =>
      rw [monic_shift, monic_succ t x (k+1), Nat.succ_sub_one]
      push_cast
      linear_combination (-t) * ih (k+1) + (-t) * (k+1 : ℝ) * ih k

/-- Diagonal self-duality. This converts the expansion of a point mass
into an ordinary polynomial norm. -/
theorem mass_charlier_symm {t : ℝ} (ht : 0 < t) (k x : ℕ) :
    mass t x * charlier t k x ^ 2 = mass t k * charlier t x k ^ 2 := by
  have he := congrArg (fun y : ℝ ↦ y ^ 2) (monic_symm t k x)
  change ((-t)^x * monic t k x)^2 = ((-t)^k * monic t x k)^2 at he
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul (-t) k, mul_comm x 2, mul_comm k 2, pow_mul,
    pow_mul (-t) 2 k, neg_sq] at he
  unfold mass charlier
  rw [div_pow, div_pow, scale_sq ht.le, scale_sq ht.le]
  field_simp
  simpa only [pow_right_comm, ← pow_mul, mul_comm 2] using he

theorem scale_raise {t : ℝ} (ht : 0 < t) (k : ℕ) :
    scale t (k+1) = t * √(((k:ℝ)+1) / t) * scale t k := by
  have hn := scale_pos ht (k+1)
  have hp := scale_pos ht k
  apply (sq_eq_sq₀ hn.le (by positivity)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), scale_sq ht.le, scale_sq ht.le,
    Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Weighted backward difference at a positive integer. -/
theorem mass_raise {t : ℝ} (ht : 0 < t) (k x : ℕ) (hx : 0 < x) :
    mass t (x-1) * charlier t k (x-1) - mass t x * charlier t k x =
      √(((k:ℝ)+1) / t) * (mass t x * charlier t (k+1) x) := by
  have he : mass t x * x = t * mass t (x-1) := by
    obtain _ | x := x
    · omega
    · simpa using mass_succ t x
  have hp := scale_pos ht k
  have hs : 0 < √(((k:ℝ)+1) / t) := by positivity
  unfold charlier
  rw [monic_succ, scale_raise ht, (eq_div_iff ht.ne').mpr ((mul_comm _ _).trans he.symm)]
  field_simp

variable {ι : Type*} [Fintype ι]

/-- Joint probability mass on the nonnegative lattice. -/
def poissonWeight (r : ι → ℝ≥0) (x : ι → ℕ) : ℝ :=
  ∏ a, mass (r a) (x a)

/-- Product Charlier polynomial evaluated on the nonnegative lattice. -/
def charlierProd (r : ι → ℝ≥0) (α x : ι → ℕ) : ℝ :=
  ∏ a, charlier (r a) (α a) (x a)

theorem poissonWeight_pos {r : ι → ℝ≥0} (hr : ∀ a, 0 < (r a : ℝ)) (x : ι → ℕ) :
    0 < poissonWeight r x := Finset.prod_pos fun a _ ↦ mass_pos (hr a) _

theorem poissonWeight_symm {r : ι → ℝ≥0} (hr : ∀ a, 0 < (r a : ℝ)) (α x : ι → ℕ) :
    poissonWeight r x * charlierProd r α x ^ 2 = poissonWeight r α * charlierProd r x α ^ 2 := by
  unfold poissonWeight charlierProd
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ mass_charlier_symm (hr a) _ _

end
end
end PolynomialVisits
