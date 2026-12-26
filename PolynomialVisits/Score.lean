module

public import PolynomialVisits.Box
public import PolynomialVisits.FixedTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Transporting a first Poisson difference -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {j : ℕ} {B : ℝ} {a : ι} {T : Finset κ} {x y : κ → ι → ℕ} {w : ι → ℤ}

/-- The first difference as a degree-one weighted Charlier polynomial. -/
def poissonScore (t : ι → ℝ≥0) (a : ι) (x : ι → ℕ) :=
  (raiseFactor t a 0 : ℂ) * weightedPoly t (bump a 0) x

theorem score_bump (ht : 0 < (t a : ℝ)) (x : ι → ℕ) :
    poissonScore t a (bump a x) = (poissonWeight t x : ℂ) - poissonWeight t (bump a x) := by
  unfold poissonScore
  rw [← weightedPoly_bump a ht]
  simp [weightedPoly, charlierProd]

theorem score_walk (ht : ∀ b, 0 < (t b : ℝ)) (hj : 0 < (j : ℝ)) (hB : 0 ≤ B)
    (hjB : ∀ b, (j : ℝ) ≤ B * (t b : ℝ))
    (hx : Set.InjOn x ↑T) (h1 : ∀ u ∈ T, InBand t (x u))
    (h2 : ∀ u ∈ T, InBand t (y u)) (hd : displacement T x y w) (a : ι) :
    errorSq T (fun u ↦ poissonWeight t (x u))
      (fun u ↦ poissonScore t a (y u) - poissonScore t a (x u)) ≤
        8 ^ length₁ w * ((8 * B + 24) * (B / j^2)) := by
  let c : (ι → ℕ) → ℂ := fun α ↦ if α = 0 then 0 else ↑(raiseFactor t a 0)
  have he : bump a 0 ≠ 0 := by
    intro he
    simpa using congrFun he a
  have hw := finite_walk (synthesisBound_of_positive ht) ht hj hB hjB
    (show c 0 = 0 by simp [c]) {bump a 0} hx h1 h2 hd
  have hc : energy j c {bump a 0} ≤ B / j^2 := by
    have hu := ht a
    have hs : ∑ b, bump a 0 b = 1 := by simp [bump, Pi.single_apply]
    have hz : raiseFactor t a 0 ^ 2 = 1 / t a := by
      simp only [raiseFactor, Pi.zero_apply, Nat.cast_zero, zero_add]
      exact sq_sqrt (by positivity)
    simp only [energy, sum_singleton, c, ite_eq_right he, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hz, chaosWeight, hs, Nat.cast_one]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ 1 / (t a : ℝ))).trans
    field_simp
    linarith [hjB a]
  simp only [synthesis, sum_singleton, c, ite_eq_right he] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity))

end
end
end PolynomialVisits
