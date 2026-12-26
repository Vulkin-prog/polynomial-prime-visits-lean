module

public import PolynomialVisits.RareCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence, relative normalization and auxiliary divisors after conditioning -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}

structure Prescription (P : ι → ℤ[X]) (s : ι → ℤ) (S : Finset ℕ) (v : ℕ → ι → ℕ)
    (N : ℕ) (C σ L : ℝ) (K : ℕ) (u₀ : ℝ) : Prop where
  scale : Scale P C σ L K
  interval : exp (σ*L) ≤ (N:ℝ)
  threshold : sieveThreshold C (σ/2000) ≤ u₀
  level : u₀ ≤ L / log L
  prime : ∀ p ∈ S, p.Prime
  size : ∀ p ∈ S, log p ≤ L/u₀
  budget : (cost S v:ℝ) ≤ exp (σ*L/100)
  admissible : 0 < model P s S v

variable (H : Prescription P s S v N C σ L K u₀)
include H

theorem Prescription.regime : Regime C (σ/2000) L u₀ :=
  H.scale.regime H.threshold H.level

theorem Prescription.rescale (ha : sieveThreshold C (σ/2000) ≤ u₁) (hb : u₁ ≤ u₀) :
    Prescription P s S v N C σ L K u₁ := by
  refine ⟨H.scale,H.interval,ha,hb.trans H.level,H.prime,?_,H.budget,H.admissible⟩
  exact fun p hp ↦ (H.size p hp).trans (div_le_div_of_nonneg_left H.regime.length.le
    (H.scale.regime ha (hb.trans H.level)).pos hb)

theorem Prescription.doubled :
    (cost S v:ℝ) ≤ exp (σ*L/50) :=
  H.budget.trans (exp_le_exp.mpr (by linarith [mul_pos H.scale.positive H.regime.length]))

theorem Prescription.relative :
    |(conditioned P s N S v).card / ((sample P s N).card : ℝ) - model P s S v| ≤
      11 * loss (σ/2000) u₀ * model P s S v := by
  rw [←condition_card H.prime]
  exact H.scale.cell H.interval H.threshold H.level H.prime H.size H.doubled s

theorem Prescription.exists_cell : 0 < (conditioned P s N S v).card := by
  have hn := H.admissible
  have hu := mul_le_mul_of_nonneg_right (loss_tiny H.regime) hn.le
  have hx := (abs_le.mp H.relative).1
  have ht : 0 < (conditioned P s N S v).card / ((sample P s N).card : ℝ) := by
    linarith
  rw [div_eq_mul_inv] at ht
  exact Nat.cast_pos.mp (pos_of_mul_pos_left ht (by positivity))

theorem Prescription.reduce {m : ℝ} (hm : 0 ≤ m)
    (hr : |average (sample P s N) (fun z ↦ f z * flag (∀ p ∈ S, order P s z p = v p))
      - m * model P s S v| ≤ 11 * loss (σ/2000) u₀ * (m * model P s S v)) :
    |average (conditioned P s N S v) f - m| ≤ 44 * loss (σ/2000) u₀ * m := by
  rw [show (44:ℝ) * loss (σ/2000) u₀ = 4 * (11 * loss (σ/2000) u₀) by ring]
  apply normalize_ratio H.admissible hm (loss_tiny H.regime) H.relative
  rw [conditioned_mul H.exists_cell f]
  exact hr

theorem Prescription.divisor (hw : ∀ p ∈ W, p.Prime) (hw' : Disjoint S W)
    (hd : d ≠ 0) (hs : d.primeFactors ⊆ W) (hd' : (d:ℝ) ≤ exp (σ*L/4)) :
    average (conditioned P s N S v) (fun z ↦ flag (d ∣ cost W (order P s z))) ≤
      3 * (C^d.primeFactors.card / d) := by
  have hm : 0 ≤ extraMass P s d :=
    prod_nonneg fun p h ↦ (upper_period (Nat.mem_primeFactors.mp h).1.pos P s _).density_nonneg
  have hh := H.scale.divisor_cell H.interval H.threshold H.level H.prime H.size
    H.doubled hw hw' hd hs hd' s
  have he (A B : Prop) : flag A * flag B = flag (A ∧ B) := by
    by_cases a : A <;> by_cases b : B <;> simp [flag,a,b]
  simp_rw [←he] at hh
  have hv := (abs_le.mp (H.reduce hm hh)).2
  linarith [mul_le_mul_of_nonneg_right (loss_tiny H.regime) hm,
    H.scale.roots.divisor s hd]

end
end
end PolynomialVisits.Valuations
