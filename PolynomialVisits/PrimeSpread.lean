module

public import PolynomialVisits.AvailableMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier damping after a general change of mass at the primes -/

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

def component {ι κ : Type*} (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool)
    (p : ℕ) (u : ι → ℕ) :=
  if cutAt (exp L) t < (p:ℝ) then φ (score m p u) else 0

def level {ι κ : Type*} (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool)
    (a : T → ι → ℕ) := φ (cutSum L t (score m) a)

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem level_eq (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool) :
    level (T := T) φ L t m = arrayImage (fun p ↦ component φ L t m p.val) := by
  funext a
  rw [level,cutSum,map_sum,arrayImage]
  exact sum_congr rfl fun p _ ↦ by unfold component; split <;> simp

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem component_zero (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool) (p : ℕ) :
    component φ L t m p 0 = 0 := by
  have he : score m p 0 = 0 := by funext i; simp [score,count]
  simp [component,he]

omit [Fintype κ] [Fintype ι] [DecidableEq κ] in
theorem component_unit (φ : (ι → ℤ) →+ (κ → ℤ)) (m : ι → Bool)
    (hp : cutAt (exp L) t < (p:ℝ)) (i : ι) :
    component φ L t m p (firstHit i) = φ (stepAt i) := by
  rw [component,ite_eq_left hp]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [stepAt,score,firstHit,count,hj]

def gain (P : ι → ℤ[X]) (s : ι → ℤ) (L t η₀ : ℝ) (p : ℕ) (i : ι) :=
  if cutAt (exp L) t < (p:ℝ) then commonPart P s p i / (2*η₀) else 0

structure Comparison (P : ι → ℤ[X]) (s : ι → ℤ) (T : Finset ℕ)
    (U : T → (ι → ℕ) → ℝ) (D : T → ℝ) (η₀ : ℝ) : Prop where
  prime : ∀ p ∈ T, p.Prime
  size : 0 < η₀
  cost : ∀ p, 0 ≤ D p
  lower : ∀ (p : T) i, commonPart P s p i * D p ≤ η₀ * U p 0 ∧
    commonPart P s p i * D p ≤ η₀ * U p (firstHit i)
  pos : ∀ p u, 0 ≤ U p u
  upper : ∀ p, ∀ V : Finset (ι → ℕ), ∑ u ∈ V, U p u ≤ D p

omit [DecidableEq κ] [Fintype κ] in
theorem Comparison.spread (hU : Comparison P s T U D η₀)
    (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool) :
    Spread φ U (fun p ↦ component φ L t m p.val) D
      (fun p ↦ gain P s L t η₀ p.val) 0 firstHit := by
  have hh := hU.size
  refine ⟨hU.pos,hU.cost,hU.upper,fun p i ↦ ?_,fun p i hi ↦ ?_⟩
  · rw [gain];split
    · exact div_nonneg (commonPart_nonneg (hU.prime _ p.2) ..) (by positivity)
    · exact le_rfl
  have hp : cutAt (exp L) t < (p.val:ℝ) := by
    by_contra hn
    simp [gain,hn] at hi
  refine ⟨fun he ↦ by simpa [firstHit] using congrFun he i,
    component_zero ..,component_unit φ m hp i,?_⟩
  have he : 2*gain P s L t η₀ p i * D p = commonPart P s p i * D p / η₀ := by
    rw [gain,ite_eq_left hp]
    field_simp
  rw [he,div_le_iff₀ hh,div_le_iff₀ hh,mul_comm (U _ _),mul_comm (U _ _)]
  exact hU.lower p i

end
end
end PolynomialVisits.Valuations
