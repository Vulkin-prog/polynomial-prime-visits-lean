module

public import PolynomialVisits.PolynomialMertens
public import PolynomialVisits.ProjectedUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact arithmetic rates and their bounded deviation from a line -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open IdealSums Polynomial

variable {P : ℤ[X]} {X B t u x y : ℝ} {p : ℕ}

def cutAt (X t : ℝ) := X ^ exp (-t)

def primeBand (x y : ℝ) : Finset ℕ := ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE

theorem mem_primeBand (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ primeBand x y ↔ p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  rw [primeBand,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_floor_iff hy,Nat.le_floor_iff hx]
  grind

theorem lower_cut (hX : 1 < X) (t : ℝ) : 1 < cutAt X t :=
  one_lt_rpow hX (exp_pos _)

theorem cutAt_anti (hX : 1 < X) (htu : t ≤ u) : cutAt X u ≤ cutAt X t :=
  rpow_le_rpow_of_exponent_le hX.le (exp_le_exp.mpr (neg_le_neg htu))

theorem upper_cut (hX : 1 < X) (hB : 1 ≤ B) (ht : 0 ≤ t) : cutAt X t ≤ X^B :=
  rpow_le_rpow_of_exponent_le hX.le ((exp_le_one_iff.mpr (by linarith)).trans hB)

theorem loglog_band (hX : 1 < X) (hB : 1 ≤ B) (t : ℝ) :
    log (log (X^B)) - log (log (cutAt X t)) = log B + t := by
  have hx := zero_lt_one.trans hX
  have hl := log_pos hX
  rw [cutAt,log_rpow hx,log_rpow hx,log_mul (by linarith : B ≠ 0) hl.ne',
    log_mul (exp_pos _).ne' hl.ne',log_exp]
  ring

def primeRate (P : ℤ[X]) (p : ℕ) : ℝ≥0 := (rho P p : ℝ≥0) / p

def modelRate (P : ℤ[X]) (X B t : ℝ) : ℝ≥0 :=
  ∑ p ∈ primeBand (cutAt X t) (X^B), primeRate P p

theorem modelRate_mono (P : ℤ[X]) (hX : 1 < X) (B : ℝ) :
    Monotone (modelRate P X B) := by
  intro t u htu
  have hx := zero_lt_one.trans hX
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ zero_le)
  intro p hp
  rw [mem_primeBand (zero_le_one.trans (lower_cut hX _).le) (by positivity)] at hp ⊢
  exact ⟨hp.1,(cutAt_anti hX htu).trans_lt hp.2.1,hp.2.2⟩

theorem modelRate_eq (P : ℤ[X]) (hX : 1 < X) (hB : 1 ≤ B) (ht : 0 ≤ t) :
    (modelRate P X B t:ℝ) =
      primeMass (rho P) (X^B) - primeMass (rho P) (cutAt X t) := by
  have hs : ⌊cutAt X t⌋₊.primesLE ⊆ ⌊X^B⌋₊.primesLE := by
    intro p hp
    obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono (upper_cut hX hB ht)),hh⟩
  rw [primeMass,primeMass,←sum_sdiff_eq_sub hs,modelRate,primeBand,NNReal.coe_sum]
  exact sum_congr rfl fun p _ ↦ by simp [primeRate,div_eq_mul_inv]

theorem modelRate_affine (h : (P.map (Int.castRingHom ℚ)).Separable) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {X t : ℝ}, 1 < X → 0 ≤ t → 3/2 ≤ cutAt X t →
      |(modelRate P X B t:ℝ) - factorCount P * t| ≤ D := by
  obtain ⟨C,hC⟩ := factor_law P h
  refine ⟨2 * |C| + |factorCount P * log B|,by positivity,fun {X t} hX ht hz ↦ ?_⟩
  have h₁ := abs_le.mp (hC (X^B) (hz.trans (upper_cut hX hB ht)))
  have h₂ := abs_le.mp (hC (cutAt X t) hz)
  have he := congrArg (fun x : ℝ ↦ (factorCount P:ℝ)*x) (loglog_band hX hB t)
  rw [modelRate_eq P hX hB ht,abs_le]
  constructor <;> linarith [le_abs_self C,le_abs_self (factorCount P * log B),
    neg_le_abs (factorCount P * log B)]

end
end
end PolynomialVisits
