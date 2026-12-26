module

public import PolynomialVisits.ScalarError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifying both sign classes with two time-independent tests -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}

/-- The value `false` designates the positive sign. -/
def sign (e : Bool) : ℂ := if e then -1 else 1

def parity (k : ℕ) := (-1:ℂ)^k

theorem sign_norm (e : Bool) : ‖sign e‖ = 1 := by cases e <;> simp [sign]

theorem parity_norm (k : ℕ) : ‖parity k‖ = 1 := by simp [parity]

theorem parity_sq (k : ℕ) : parity k * parity k = 1 := by
  rw [←sq,parity,←pow_mul,mul_comm,pow_mul]
  simp

def Carries (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (S : Finset ℕ) : Prop :=
  ∀ j ∈ S, ∀ x ∈ E, f x = W x * sign (σ j x) * parity (Z j x)

def atom (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (j : ℕ) (ε : Bool) (k : ℕ) :=
  complexMean E (fun x ↦ if σ j x = ε ∧ Z j x = k then W x else 0)

def splitWeight (ε : Bool) (k : ℕ) (u v : ℂ) := (u + sign ε * parity k * v) / 2

def coefficient (E : Finset ℕ) (W f : ℕ → ℂ) (ε : Bool) (k : ℕ) :=
  splitWeight ε k (complexMean E W) (complexMean E f)

def tvError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) (ε : Bool) (k : ℕ) :=
  atom E Z W σ j ε k - coefficient E W f ε k * mass (b*j) k

def peakError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) (ε : Bool) (k : ℕ) :=
  (√(j:ℝ):ℂ) * atom E Z W σ j ε k - coefficient E W f ε k * gaussian b j k

def totalError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) :=
  ∑ ε : Bool, variationNorm (tvError E Z W f σ b j ε)

def maxError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) :=
  ⨆ x : Bool × ℕ, ‖peakError E Z W f σ b j x.1 x.2‖

theorem split_le (ε : Bool) (k : ℕ) (u v : ℂ) :
    ‖splitWeight ε k u v‖ ≤ (‖u‖+‖v‖)/2 := by
  rw [splitWeight,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le ..).trans ?_) (by norm_num)
  rw [norm_mul,norm_mul,sign_norm,parity_norm,one_mul,one_mul]

theorem split_sq (ε : Bool) (k : ℕ) (u v : ℂ) :
    ‖splitWeight ε k u v‖^2 ≤ (‖u‖^2+‖v‖^2)/2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (split_le ε k u v) 2).trans (by nlinarith [sq_nonneg (‖u‖-‖v‖)])

variable (h : Carries E Z W f σ S) (hj : j ∈ S)

include h hj in
theorem Carries.atom_eq (ε : Bool) (k : ℕ) :
    atom E Z W σ j ε k = splitWeight ε k (density E Z W j k) (density E Z f j k) := by
  unfold atom splitWeight density complexMean
  rw [←mul_div_assoc,←add_div,div_right_comm,Finset.mul_sum,←Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_div]
  refine congrArg (· / (E.card:ℂ)) (sum_congr rfl fun x hx ↦ ?_)
  rw [h j hj x hx]
  by_cases hk : Z j x = k
  · rw [hk]
    have he : sign ε * parity k * (W x * sign (σ j x) * parity k) =
        W x * sign ε * sign (σ j x) := by
      calc
        _ = W x * sign ε * sign (σ j x) * (parity k * parity k) := by ring
        _ = _ := by rw [parity_sq,mul_one]
    rw [ite_eq_left rfl,ite_eq_left rfl,he]
    cases ε <;> cases hs : σ j x <;> simp [hs,hk,sign]
  simp [hk]

include h hj in
theorem Carries.tv (b : ℝ) (ε : Bool) (k : ℕ) :
    tvError E Z W f σ b j ε k = splitWeight ε k
      (discrepancy E Z b W j k) (discrepancy E Z b f j k) := by
  rw [tvError,h.atom_eq hj,coefficient]
  unfold discrepancy splitWeight
  ring

include h hj in
theorem Carries.peak (b : ℝ) (ε : Bool) (k : ℕ) :
    peakError E Z W f σ b j ε k = splitWeight ε k
      (localError E Z b W j k) (localError E Z b f j k) := by
  rw [peakError,h.atom_eq hj,coefficient]
  unfold localError splitWeight
  ring

end
end
end PolynomialVisits.Signs
