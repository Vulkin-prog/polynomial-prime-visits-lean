module

public import PolynomialVisits.SignedLaw
import Mathlib.Tactic.Linarith

/-! # Decomposition by the common shift -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}

def liftN (N : ι → ℕ → Ω → ℕ) (j : ℕ) (ω : Ω) : ι → ℤ :=
  fun a ↦ N a j ω

omit [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] in
theorem liftN_measurable (hn : ∀ a, Measurable (N a j)) : Measurable (liftN N j) := by
  refine Measurable.of_eval fun a ↦ ?_
  exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp (hn a)

omit [IsProbabilityMeasure μ] [DecidableEq ι] [Fintype ι] [MeasurableSpace Ω] in
theorem liftN_iff {x : ι → ℤ} (hx : ∀ b, 0 ≤ x b) (ω : Ω) :
    liftN N j ω = x ↔ (fun a ↦ N a j ω) = countsOf x := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun a ↦ by
    have := hx a
    unfold liftN countsOf
    omega

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
theorem weightedLaw_lift {x : ι → ℤ} (hx : ∀ b, 0 ≤ x b) :
    weightedLaw μ F (liftN N j) x = ∫ ω, F ω * (cellAt N j (countsOf x) ω : ℂ) ∂μ := by
  unfold weightedLaw
  congr 1
  funext ω
  simp [Set.indicator, liftN_iff hx, cellAt, cell]
  split <;> simp_all

omit [DecidableEq ι] in
theorem Counts.centered_cell (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (hF : UnitTest μ F) (x : ι → ℤ) :
    extendCounts (centered μ N F j) x =
      weightedLaw μ F (liftN N j) x - (∫ ω, F ω ∂μ) * qC (fun a ↦ r a j) x := by
  by_cases hx : ∀ a, 0 ≤ x a
  · rw [extendCounts_eq _ hx, weightedLaw_lift hx, qC, qMass_eq hx]
    have hc : MemLp (fun ω ↦ (cellAt N j (countsOf x) ω : ℂ)) 2 μ :=
      (hn.cell_L2 hj (countsOf x)).ofReal
    have hi := hF.sq.integrable_mul hc
    have hu := (memLp_const (μ := μ) (p := 2) (∫ ω, F ω ∂μ)).integrable_mul hc
    have hv := hn.cell_int hj (countsOf x) (fun _ ↦ 1)
    simp only [mul_one] at hv
    unfold centered
    simp_rw [sub_mul]
    exact (integral_sub hi hu).trans (by
      simp only [Pi.mul_apply, integral_const_mul, integral_complex_ofReal, hv])
  · have hh (ω) : liftN N j ω ≠ x := by
      intro he
      exact hx (he ▸ fun a ↦ Int.natCast_nonneg (N a j ω))
    simp [qC, qMass, extendCounts, hx, weightedLaw, Set.indicator, hh]

def fiberTest (U : Ω → ι → ℤ) (F : Ω → ℂ) (w : ι → ℤ) := {ω | U ω = w}.indicator F

def fiberError (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (U : Ω → ι → ℤ) (w : ι → ℤ) (j : ℕ) (x : ι → ℤ) :=
  weightedLaw μ (fiberTest U F w) (liftN N j) (x-w) -
    weightedLaw μ (fiberTest U F w) (liftN N j) x -
    (∫ ω, fiberTest U F w ω ∂μ) * correction (fun a ↦ r a j) (fun a ↦ w a) x

theorem Counts.fiberError_eq (hn : Counts μ r N L M) (hj : j ∈ Icc L M)
    (hU : Measurable U) (hF : UnitTest μ F) (w x : ι → ℤ) :
    fiberError μ r N F U w j x =
      (extendCounts (centered μ N (fiberTest U F w) j) (x-w) -
        extendCounts (centered μ N (fiberTest U F w) j) x) +
        (∫ ω, fiberTest U F w ω ∂μ) * remainder (fun a ↦ r a j) w x := by
  have hf : UnitTest μ (fiberTest U F w) := hF.cut (measurableSet_eq_fun hU measurable_const)
  rw [hn.centered_cell hj hf, hn.centered_cell hj hf, fiberError, remainder]
  ring

end
end
end PolynomialVisits
