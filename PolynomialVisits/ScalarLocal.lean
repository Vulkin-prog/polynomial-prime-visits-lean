module

public import PolynomialVisits.BlockApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar Gaussian profile and the exact cost of the weighted local bound -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}

def gaussian (b : ℝ) (j k : ℕ) :=
  exp (-(((k:ℝ)-b*j)^2)/(2*b*j)) / √(2*π*b)

def scalar (k : ℕ) := fun _ : Unit ↦ (k:ℤ)

def identity := AddMonoidHom.id (Unit → ℤ)

theorem scalar_normal (b : ℝ) (hj : 0 < j) (k : ℕ) :
    normalProfile identity (fun _ ↦ b) j (scalar k) = gaussian b j k := by
  rw [normalProfile_formula _ _ (by positivity : 0 < (j:ℝ)),gaussian]
  rw [Matrix.inv_subsingleton,Matrix.det_unique,sqrt_mul (by positivity : (0:ℝ) ≤ 2*π)]
  simp [toRealVec,scalar,realImage,identity,diffusion,stepAt,Matrix.mulVec,
    dotProduct,Ring.inverse_eq_inv]
  congr 2
  ring

theorem scalar_poisson (t : Unit → ℝ≥0) (k : ℕ) :
    qC t (scalar k) = (mass (t ()) k:ℂ) := by
  have hh (a) : 0 ≤ scalar k a := Int.natCast_nonneg _
  rw [qC,qMass_eq hh]
  simp [poissonWeight,countsOf,scalar]

theorem mass_sqrt (j : ℕ) : visitMass 1 j ≤ 2 * √(j:ℝ) := by
  induction j with
  | zero => simp [visitMass]
  | succ j ih =>
    rw [visitMass,sum_range_succ,←visitMass,atomScale,pow_one,Nat.cast_succ]
    have he : 1 / √((j:ℝ)+1) ≤ 2*(√((j:ℝ)+1)-√(j:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) j),sq_sqrt
        (show (0:ℝ) ≤ j+1 by positivity),sq_nonneg (√((j:ℝ)+1)-√(j:ℝ))]
    linarith

theorem harmonic_weight (hj : 0 < j) : 1 / (j:ℝ) ≤ 2 * visitWeight 1 j := by
  have hh := mul_le_mul_of_nonneg_left (mass_sqrt j) (sqrt_nonneg (j:ℝ))
  rw [visitWeight,atomScale,pow_one,←mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (visitMass_pos 1 hj))]
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) j)]

theorem normal_bound {b : ℝ} (hb : 0 ≤ b) (hj : 0 < j) (k : Unit → ℤ) :
    |normalProfile identity (fun _ ↦ b) j k| ≤ 1 / √(2*π*b) := by
  have hh : normalProfile identity (fun _ ↦ b) j k =
      exp (-(((k ():ℝ)-b*j)^2)/(2*b*j)) / √(2*π*b) := by
    rw [normalProfile_formula _ _ (by positivity : 0 < (j:ℝ))]
    rw [Matrix.inv_subsingleton,Matrix.det_unique,sqrt_mul (by positivity : (0:ℝ) ≤ 2*π)]
    simp [toRealVec,realImage,identity,diffusion,stepAt,Matrix.mulVec,
      dotProduct,Ring.inverse_eq_inv]
    congr 2
    ring
  rw [hh,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (sqrt_nonneg _)

theorem mean_le (h : ∀ a ∈ E, ‖F a‖ ≤ 1) : ‖complexMean E F‖ ≤ 1 := by
  rw [complexMean,norm_div,Complex.norm_natCast]
  rcases E.eq_empty_or_nonempty with he|he
  · simp [he]
  refine (div_le_iff₀ (by exact_mod_cast he.card_pos : 0 < (E.card:ℝ))).mpr ?_
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

def density (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (F : ℕ → ℂ) (j k : ℕ) :=
  complexMean E (fun x ↦ if Z j x = k then F x else 0)

def discrepancy (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (b : ℝ) (F : ℕ → ℂ) (j k : ℕ) :=
  density E Z F j k - complexMean E F * mass (b*j) k

def localError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (b : ℝ) (F : ℕ → ℂ) (j k : ℕ) :=
  (√(j:ℝ):ℂ) * density E Z F j k - (gaussian b j k:ℂ) * complexMean E F

def Controls (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (b : ℝ) (S : Finset ℕ) (Q R : ℝ) :=
  ∀ F : ℕ → ℂ, (∀ a ∈ E, ‖F a‖ ≤ 1) →
    (∑ j ∈ S, variationNorm (discrepancy E Z b F j)^2 / (j:ℝ) ≤ Q) ∧
    ∃ B : ℕ → ℝ, (∀ j ∈ S, ∀ k, ‖localError E Z b F j k‖^2 ≤ B j) ∧
      ∑ j ∈ S, B j / (j:ℝ) ≤ R

end
end
end PolynomialVisits.Signs
