module

public import PolynomialVisits.CellSmoothing
public import PolynomialVisits.RankinBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected concentration with arbitrary prime dependent powers of the height -/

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
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
  (H : RootLimit P C) (h : Regime C c L u₀)
  (hf : RateError P B F) (hd : Carrier P s d)
  (ha : 0 ≤ A) (hr : log d ≤ A*L) (hl : 1 ≤ log L)
  (ht : 32 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t) (hu : u₀ ≤ 2*t^2)
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {U : T → (ι → ℕ) → ℝ} {D : T → ℝ} {η₀ : ℝ}

variable (h₀ : onset ι C A B F ≤ t) (hT : band L t u₀ ⊆ T)
  (hφ : Lifts φ l)
  {a₀ : κ → ℤ}
variable {w₀ : T → ℝ} (hp : ∀ p ∈ T, p.Prime)
  (hw : ∀ p, 1 ≤ w₀ p) (hratio : ∀ p : T, w₀ p / p.val ≤ 3/4)

def powerWeight (P : ι → ℤ[X]) (s : ι → ℤ) (w₀ : T → ℝ) (p : T) (u : ι → ℕ) :=
  exactMass P s p u * (w₀ p)^high u

def powerCost (C : ℝ) (w₀ : T → ℝ) (p : T) :=
  exp (4*C*(w₀ p - 1)/p.val)

def localBound (l : κ → ι → ℤ) (C : ℝ) :=
  smoothing κ (slopeDecay l (1/(4*exp (4*C))))

omit [DecidableEq ι] [DecidableEq κ] in
theorem localBound_nonneg (l : κ → ι → ℤ) (C : ℝ) : 0 ≤ localBound l C :=
  smoothing_nonneg ..

include H hp hw hratio in
omit [DecidableEq ι] in
theorem RootLimit.comparison (s : ι → ℤ) :
    Comparison P s T (powerWeight P s w₀) (powerCost C w₀) (exp (4*C)) := by
  have hc := H.pos
  refine ⟨hp,exp_pos _,fun p ↦ (exp_pos _).le,fun p i ↦ ?_,fun p u ↦
    mul_nonneg (exact_nonneg (hp _ p.2) ..) (pow_nonneg (zero_le_one.trans (hw p)) _),
    fun p V ↦ H.exact_exp (hp _ p.2) s V (hw p) (hratio p)⟩
  have ha : powerCost C w₀ p ≤ exp (4*C) := by
    have hpp : 0 < (p.val : ℝ) := by exact_mod_cast (hp _ p.2).pos
    rw [powerCost,exp_le_exp,mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (le_trans (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hpp.le)
        ((hratio p).trans (by norm_num)))
  have hb (u : ι → ℕ) (h' : commonPart P s p i ≤ exactMass P s p u) :
      commonPart P s p i * powerCost C w₀ p ≤ exp (4*C) * powerWeight P s w₀ p u := by
    rw [mul_comm]
    exact mul_le_mul ha (h'.trans (le_mul_of_one_le_right (exact_nonneg (hp _ p.2) ..)
      (one_le_pow₀ (hw p)))) (commonPart_nonneg (hp _ p.2) ..) (exp_pos _).le
  exact ⟨hb 0 (min_le_left ..),hb (firstHit i) (min_le_right ..)⟩

include H h hf hd ha hr hl hz hu h₀ hT hφ hp hw hratio in
theorem power_peak (m : ι → Bool) (k : κ → ℤ)
    (Q : (T → ι → ℕ) → Prop) {b R₀ : ℝ} (hb : 0 < b)
    (hw' : ∀ a, Q a → distribution P s T a * b ≤ arrayWeight (powerWeight P s w₀) a)
    (he : (∏ p, powerCost C w₀ p) ≤ R₀ * b) :
    √t ^ Fintype.card κ * prob (distribution P s T)
        (fun a ↦ level φ L t m a = k ∧ Q a) ≤ R₀ * localBound l C :=
  Comparison.probability H h hf hd ha hr hl hz hu h₀ hT
    (H.comparison hp hw hratio s) hφ m k Q hb hw' he

include H h hf hd ha hr hl hz hu h₀ hT hφ hp in
theorem atoma (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (distribution P s T)
        (fun a ↦ level φ L t m a = k) ≤ localBound l C := by
  have hx (p : T) : (1:ℝ) / p.val ≤ 3/4 := by
    have hh : (2:ℝ) ≤ p.val := by exact_mod_cast (hp _ p.2).two_le
    rw [div_le_iff₀ (by linarith : 0 < (p.val:ℝ))]
    linarith
  have he (a : T → ι → ℕ) (_ : True) :
      distribution P s T a * 1 ≤ arrayWeight (powerWeight P s (fun _ ↦ 1)) a := by
    simp [arrayWeight,powerWeight,distribution]
  simpa using power_peak H h hf hd ha hr hl hz hu h₀ hT hφ hp
    (w₀ := fun _ ↦ 1) (fun _ ↦ le_rfl) hx m k (fun _ ↦ True) (R₀ := 1) zero_lt_one he
    (by simp [powerCost])

end
end
end PolynomialVisits.Valuations
