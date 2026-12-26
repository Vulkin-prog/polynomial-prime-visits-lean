module

public import PolynomialVisits.ResidueModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local exponential moments from the uniform valuation tail -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}

theorem power_indicator (t : ℝ) (a : ℕ) {n : ℕ} (h : a ≤ n) :
    t^a = 1 + (t-1) * ∑ i ∈ range n, t^i * flag (i+1 ≤ a) := by
  have he : ∑ i ∈ range n, t^i * flag (i+1 ≤ a) = ∑ i ∈ range a, t^i := by
    symm
    refine Eq.trans ?_ (sum_subset (range_mono h) (f := fun i ↦
      t^i * flag (i+1 ≤ a)) ?_)
    · exact sum_congr rfl fun i hi ↦ by simp [flag,mem_range.mp hi]
    · intro i hi hx
      simp only [mem_range] at hx
      simp [flag,hx]
  rw [he,mul_comm (t-1),geom_sum_mul]
  ring

theorem geom_four {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 3/4) (n : ℕ) :
    ∑ i ∈ range n, t^i ≤ 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    nlinarith

theorem RootLimit.exact_exp (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ)
    (V : Finset (ι → ℕ)) {t : ℝ} (ht : 1 ≤ t) (hu : t / p ≤ 3/4) :
    (∑ u ∈ V, exactMass P s p u * t^(high u)) ≤
      exp (4*C * (t - 1) / p) := by
  let n := V.sup high
  let a := exactMass P s p
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h₁ : 0 ≤ t := zero_le_one.trans ht
  have h₂ : (∑ u ∈ V, a u * t^(high u)) =
      (∑ u ∈ V, a u) + (t-1) * ∑ i ∈ range n, t^i *
        ∑ u ∈ V, a u * flag (i+1 ≤ high u) := by
    conv_rhs =>
      arg 2
      arg 2
      enter [2,i]
      rw [mul_sum]
    rw [sum_comm,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun u h ↦ ?_
    have hb : high u ≤ n := le_sup h
    rw [power_indicator t _ hb]
    simp_rw [mul_left_comm (t^_) (a u), ←mul_sum]
    ring
  have h₃ : (∑ i ∈ range n, t^i * ∑ u ∈ V, a u * flag (i+1 ≤ high u)) ≤
      C / p * 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_four (by positivity) hu n)
      (div_nonneg H.pos h₀.le))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ le_trans
      (mul_le_mul_of_nonneg_left (H.upper_finite hp s V (Nat.succ_pos i))
        (pow_nonneg h₁ i)) ?_
    rw [div_pow,pow_succ]
    exact le_of_eq (by field_simp)
  rw [show exactMass P s p = a from rfl,h₂]
  refine le_trans (add_le_add (H.exact_le hp s V)
    (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht))) ?_
  exact le_trans (le_of_eq (by ring)) (add_one_le_exp _)

end
end
end PolynomialVisits.Valuations
