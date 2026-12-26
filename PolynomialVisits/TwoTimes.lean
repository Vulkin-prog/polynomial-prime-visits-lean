module

public import PolynomialVisits.Charlier
public import PolynomialVisits.PoissonShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two Poisson observations

A purely discrete proof of (chcorr) in one coordinate. The law of the
increment may be left unspecified once the two marginal laws and
independence from the earlier count are available.
-/

namespace PolynomialVisits
open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r s : ℝ≥0} {X Y : Ω → ℕ}

/-- The raising operator on the first observation transfers one
forward difference to the second observation. -/
theorem monic_transfer (hx : HasLaw X (poissonMeasure r) μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (k : ℕ) (g : ℕ → ℝ) {a b : ℝ}
    (hu : HasMean μ (fun ω ↦ monic r k (X ω) * g (X ω + Y ω)) a)
    (hv : HasMean μ (fun ω ↦ monic r k (X ω) * g (X ω + Y ω + 1)) b) :
    HasMean μ (fun ω ↦ monic r (k+1) (X ω) * g (X ω + Y ω)) (r * (b-a)) := by
  have hw := poisson_shift hx hy hi (fun x y ↦ monic r k x * g (x+y+1)) hv
  refine (hw.sub (hu.mul r)).congr ?_ (by ring)
  intro ω
  rw [monic_succ]
  cases X ω with
  | zero => simp [mul_assoc]
  | succ x =>
    rw [Nat.succ_sub_one, Nat.succ_add]
    ring

theorem monic_mean (hx : HasLaw X (poissonMeasure r) μ) (k : ℕ) :
    HasMean μ (fun ω ↦ monic r k (X ω)) (if k = 0 then 1 else 0) := by
  induction k with
  | zero => exact HasMean.one
  | succ k ih =>
    have hk : HasMean μ (fun ω ↦ monic r k (X ω) * 1) (if k = 0 then 1 else 0) := by
      simpa using ih
    simpa using (monic_transfer hx aemeasurable_const (indepFun_const_right X 0) k
      (fun _ ↦ 1) hk hk)

/-- Both observations share the first count, and `Y` is independent of it. -/
theorem monic_pair (hx : HasLaw X (poissonMeasure r) μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (hz : HasLaw (X+Y) (poissonMeasure s) μ) (k l : ℕ) :
    HasMean μ (fun ω ↦ monic r k (X ω) * monic s l ((X+Y) ω))
      (if k = l then (r : ℝ) ^ k * k.factorial else 0) := by
  induction k generalizing l with
  | zero =>
    simpa only [monic_zero, one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, eq_comm]
      using monic_mean hz l
  | succ k ih =>
    cases l with
    | zero => simpa using monic_mean hx (k+1)
    | succ l =>
      let a := if k = l+1 then (r : ℝ) ^ k * k.factorial else 0
      let b := if k = l then (r : ℝ) ^ k * k.factorial else 0
      have hv : HasMean μ (fun ω ↦ monic r k (X ω) * monic s (l+1) (X ω + Y ω + 1))
          (a + (l+1 : ℝ) * b) := by
        refine ((ih (l+1)).add ((ih l).mul (l+1))).congr ?_ rfl
        intro ω
        rw [monic_shift, Pi.add_apply]
        ring
      have he := monic_transfer hx hy hi k (monic s (l+1)) (ih (l+1)) hv
      refine he.congr (fun _ ↦ rfl) ?_
      change _ = (r : ℝ) * (a + (l+1 : ℝ) * b - a)
      simp only [add_sub_cancel_left, Nat.succ.injEq]
      by_cases h : k = l
      · subst l
        simp only [b, ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      · simp [b, h]

/-- Joint orthogonality for a scalar Poisson process at two times. -/
theorem charlier_pair (hx : HasLaw X (poissonMeasure r) μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (hz : HasLaw (X+Y) (poissonMeasure s) μ)
    (hr : 0 < (r : ℝ)) (hs : 0 < (s : ℝ)) (k l : ℕ) :
    HasMean μ (fun ω ↦ charlier r k (X ω) * charlier s l ((X+Y) ω))
      (if k = l then (Real.sqrt ((r : ℝ) / s)) ^ k else 0) := by
  refine ((monic_pair hx hy hi hz k l).mul (scale r k * scale s l)⁻¹).congr ?_ ?_
  · intro ω
    rw [charlier, charlier, div_mul_div_comm, div_eq_inv_mul]
  · split
    · subst l
      rw [← scale_ratio hr hs, div_eq_inv_mul]
    · rw [mul_zero]

end
end
end PolynomialVisits
