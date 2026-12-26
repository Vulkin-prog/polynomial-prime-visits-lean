module

public import PolynomialVisits.ShiftBound
public import PolynomialVisits.Minkowski
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summing the central part of Proposition 7.1 -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

/-- Only finitely many shifts contribute to the main term at a given time. -/
def short (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℝ) : Finset (ι → ℤ) :=
  (box (fun _ ↦ 0) R).filter (fun w ↦ (length₁ w : ℝ) ≤ R)

@[simp] theorem mem_short {R : ℝ} : w ∈ short ι R ↔ (length₁ w : ℝ) ≤ R := by
  rw [short, mem_filter, and_iff_right_iff_imp]
  intro hw
  refine mem_box.mpr fun a ↦ ?_
  simpa using (coord_le_length w a).trans hw

def core (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (U : Ω → ι → ℤ) (δ : ℝ) (j : ℕ) (x : ι → ℤ) :=
  if x ∈ box (fun a ↦ r a j) (δ * j) then
    ∑ w ∈ short ι (δ * j), fiberError μ r N F U w j x else 0

def shiftBudget (μ : Measure Ω) (U : Ω → ι → ℤ) (D : ℝ) :=
  ∀ W : Finset (ι → ℤ), ∑ w ∈ W, √(8 ^ length₁ w * μ.real {ω | U ω = w}) ≤ D

omit [IsProbabilityMeasure μ] in
theorem core_sum (hδ : 0 < δ) (hj : j ≤ M) {x : ι → ℤ}
    (hx : x ∈ box (fun a ↦ r a j) (δ * j)) :
    core μ r N F U δ j x = ∑ w ∈ short ι (δ * M),
      if (length₁ w : ℝ) ≤ δ * j then fiberError μ r N F U w j x else 0 := by
  rw [core, ite_eq_left hx, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext w
  rw [mem_filter, mem_short, mem_short, iff_comm, and_iff_right_iff_imp]
  exact fun hw ↦ hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hδ.le)

theorem Counts.core_bound (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h) (hU : Measurable U) (hF : UnitTest μ F)
    (hδ : 0 < δ) (hs : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ))
    {D : ℝ} (hb : shiftBudget μ U D) :
    ∑ j ∈ Icc L M, boxCost r δ j (core μ r N F U δ j) ≤ slopeCost δ h * D^2 := by
  let W := short ι (δ * M)
  let q (j : ℕ) := qMass (fun a ↦ r a j)
  let t (j : ℕ) := box (fun a ↦ r a j) (δ * j)
  let g (w : ι → ℤ) (j : ℕ) (x : ι → ℤ) :=
    if (length₁ w : ℝ) ≤ δ * j then fiberError μ r N F U w j x else 0
  have he (w : ι → ℤ) : ∑ j ∈ Icc L M, boxCost r δ j (g w j) =
      ∑ j ∈ admissibleTimes L M δ w, boxCost r δ j (fiberError μ r N F U w j) := by
    rw [admissibleTimes, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hw : (length₁ w : ℝ) ≤ δ * j <;> simp [g, hw, boxCost, errorSq]
  have hf : ∑ j ∈ Icc L M, boxCost r δ j (core μ r N F U δ j) =
      ∑ j ∈ Icc L M, errorSq (t j) (q j) (fun x ↦ ∑ w ∈ W, g w j x) :=
    sum_congr rfl fun j hj ↦ errorSq_congr
      (fun x hx ↦ core_sum hδ (mem_Icc.mp hj).2 hx)
  have hc := slopeCost_nonneg hδ h
  have hh : √(∑ j ∈ Icc L M, boxCost r δ j (core μ r N F U δ j)) ≤ √(slopeCost δ h) * D := by
    rw [hf]
    refine (multiple_sum _ _ _ _ _ (fun j x ↦ qMass_nonneg _ x)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb W) (sqrt_nonneg (slopeCost δ h)))
    rw [mul_sum]
    refine sum_le_sum fun w _ ↦ ?_
    rw [← sqrt_mul hc]
    apply sqrt_le_sqrt
    exact (he w).le.trans (hn.fiber_bound ht hU hF hδ hs w)
  simpa only [mul_pow, sq_sqrt hc] using (sqrt_le_iff.mp hh).2

end
end
end PolynomialVisits
