module

public import PolynomialVisits.CollisionProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single bounded weight for the two-copy test -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Blocks
variable {α : Type*} {U V : ℕ → α → ℕ} {a₁ a₂ : ℕ → α → Bool}
  {w g : α → ℂ} {e : Finset α}

def Paired (e : Finset α) (w g : α → ℂ) (U V : ℕ → α → ℕ)
    (a₁ a₂ : ℕ → α → Bool) (S : Finset ℕ) :=
  ∀ j ∈ S, ∀ z ∈ e, g z =
    w z * (sign (a₁ j z) * parity (U j z)) * (sign (a₂ j z) * parity (V j z))

def pairedTest (w g : α → ℂ) (z : α) := (w z + g z) / 2

def collision (e : Finset α) (w : α → ℂ) (U V : ℕ → α → ℕ)
    (a₁ a₂ : ℕ → α → Bool) (j : ℕ) :=
  (√(j:ℝ):ℂ) * sampleMean e
    (fun z ↦ if a₁ j z = a₂ j z ∧ U j z = V j z then w z else 0)

def CollisionTest (e : Finset α) (w g : α → ℂ) (U V : ℕ → α → ℕ)
    (a₁ a₂ : ℕ → α → Bool) (S : Finset ℕ) (b R : ℝ) :=
  ∑ j ∈ S, ‖collision e w U V a₁ a₂ j -
      (sampleMean e w + sampleMean e g)/(4*(√(π*b):ℂ))‖^2 / (j:ℝ) ≤ R

theorem test_le (hw : ∀ z ∈ e, ‖w z‖ ≤ 1) (hg : ∀ z ∈ e, ‖g z‖ ≤ 1) :
    ∀ z ∈ e, ‖pairedTest w g z‖ ≤ 1 := by
  intro z hz
  rw [pairedTest,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  exact (norm_add_le ..).trans ((add_le_add (hw z hz) (hg z hz)).trans_eq (by norm_num))

theorem test_mean (e : Finset α) (w g : α → ℂ) (b : ℝ) :
    ((1/(2*√(π*b)):ℝ):ℂ) * sampleMean e (pairedTest w g) =
      (sampleMean e w + sampleMean e g)/(4*(√(π*b):ℂ)) := by
  simp only [sampleMean,pairedTest,←sum_div,sum_add_distrib]
  push_cast
  ring

theorem Paired.event (h : Paired e w g U V a₁ a₂ S) (hj : j ∈ S) {z : α} (hz : z ∈ e) :
    (if U j z = V j z then pairedTest w g z else 0) =
      if a₁ j z = a₂ j z ∧ U j z = V j z then w z else 0 := by
  by_cases hu : U j z = V j z
  · have hh : g z = w z * sign (a₁ j z) * sign (a₂ j z) := by
      rw [h j hj z hz,hu]
      calc
        _ = w z * sign (a₁ j z) * sign (a₂ j z) * (parity (V j z) * parity (V j z)) := by ring
        _ = _ := by rw [parity_sq,mul_one]
    rw [pairedTest,hh]
    cases h₁ : a₁ j z <;> cases h₂ : a₂ j z <;> simp [hu,sign]
  simp [hu]

end Signs

end
end
end PolynomialVisits
