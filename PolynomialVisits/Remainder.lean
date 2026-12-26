module

public import PolynomialVisits.PoissonExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Proposition 7.1 for a joint process and a single common shift -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

def tailConstant (d : ℕ) (C δ B D : ℝ) :=
  √2 * D + (√((2 + 2 * d * C) * (2 * d)) * (1-geom B δ)⁻¹ +
    √((18+2*d)*C/δ^4) * squareSeries)

theorem sqrt_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x + √y := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt hx, sq_sqrt hy]
  linarith [mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

theorem rare_sqrt {d j : ℕ} {C δ B P E : ℝ} (hc : 0 ≤ C) (hδ : 0 < δ)
    (he : 0 ≤ E) (hp : P ≤ 2 * d * (geom B δ ^ j)^2) :
    √(rareCost d C (δ * j) E P) ≤
      √2 * √E + (√((2 + 2 * d * C) * (2 * d)) * geom B δ ^ j +
        √((18+2*d)*C/δ^4) * (1 / (j:ℝ)^2)) := by
  have hg : 0 < geom B δ := exp_pos _
  let M := (2 + 2 * d * C) * (2 * d)
  let A := (18+2*d)*C/δ^4
  have hm : 0 ≤ M := by unfold M; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have hu : rareCost d C (δ * j) E P ≤
      2 * E + (M * (geom B δ ^ j)^2 + A * (1 / (j:ℝ)^2)^2) := by
    unfold rareCost M A
    have hh := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 2 + 2 * (d:ℝ) * C by positivity)
    rw [mul_pow δ, div_pow, one_pow, ← pow_mul (j:ℝ), show 2 * 2 = 4 from rfl,
      mul_one_div, mul_assoc (2 + 2 * (d:ℝ) * C)]
    exact add_le_add le_rfl (add_le_add hh (le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)))
  refine (sqrt_le_sqrt hu).trans ((sqrt_subadd (by positivity) (by positivity)).trans ?_)
  refine add_le_add (by rw [sqrt_mul (by norm_num)]) ?_
  refine (sqrt_subadd (by positivity) (by positivity)).trans_eq ?_
  rw [sqrt_mul hm, sqrt_mul ha, sqrt_sq (by positivity), sqrt_sq (by positivity)]
variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Ω → ℂ}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h j : ℕ}
  {U : Ω → ι → ℤ} {δ : ℝ} {w : ι → ℤ}


variable {C D B : ℝ} {J : Finset ℕ} {Z : ℕ → Ω → ι → ℤ}

def mismatch (μ : Measure Ω) (N : ι → ℕ → Ω → ℕ) (U : Ω → ι → ℤ)
    (Z : ℕ → Ω → ι → ℤ) (j : ℕ) :=
  μ.real {ω | Z j ω ≠ liftN N j ω + U ω}

def rest (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (Z : ℕ → Ω → ι → ℤ) (F : Ω → ℂ) (U : Ω → ι → ℤ) (δ : ℝ) (j : ℕ) (x : ι → ℤ) :=
  atomR (fun a ↦ r a j) (Z j) (liftN N j) μ F U x - core μ r N F U δ j x

theorem Counts.rest_bound (hn : Counts μ r N L M)
    (hy : ∀ j ∈ J, ∀ a, Measurable (N a j)) (hx : ∀ j ∈ J, Measurable (Z j))
    (hJ : J ⊆ Icc L M) (hδ : 0 < δ) (hr : ∀ j ∈ J, 2 ≤ δ * j)
    (hb : 0 < B) (hu : ∀ j ∈ J, ∀ a, (r a j:ℝ) ≤ B * j)
    (hc : 0 ≤ C) (hm : ShiftMoment μ U C) (hU : Measurable U) (hF : UnitTest μ F)
    (he : ∑ j ∈ J, √(mismatch μ N U Z j) ≤ D) :
    (∀ j ∈ J, Summable (rest μ r N Z F U δ j)) ∧
    ∑ j ∈ J, √(∑' x, ‖rest μ r N Z F U δ j x‖) ≤ tailConstant (Fintype.card ι) C δ B D := by
  have h (j) (hj : j ∈ J) := hn.rare (hJ hj) (hy j hj) (hx j hj) (hr j hj) hm hU hF
  refine ⟨fun j hj ↦ (h j hj).summable, ?_⟩
  have ht (j) (hj : j ∈ J) := (sqrt_le_sqrt (h j hj).bound).trans
    (rare_sqrt hc hδ measureReal_nonneg (hn.poisson_far (hJ hj) (hy j hj) hb hδ (hu j hj)))
  refine (sum_le_sum ht).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
    (add_le_add (mul_le_mul_of_nonneg_left (geom_sum hb hδ J) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (squareSeries_bound J) (sqrt_nonneg _)))

def centralConstant (d : ℕ) (h : ℕ) (δ C : ℝ) :=
  slopeCost δ h * (√(geometricMass ^ d) * √C)^2

/-- Proposition 7.1. The Poisson process can depend on the shift and
on the bounded test. The dimension, growth, box radius, exponential
moment and mismatch budget are the only parameters of the bounds. -/
theorem Counts.decomposition (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
    (hJ : J ⊆ Icc L M) (hδ : 0 < δ)
    (hs : ∀ j ∈ Icc L M, ∀ b, 4 * (δ * j) ≤ (r b j : ℝ))
    (hr : ∀ j ∈ J, 2 ≤ δ * j)
    (hb : 0 < B) (hu : ∀ j ∈ J, ∀ a, (r a j:ℝ) ≤ B * j)
    (hy : ∀ j ∈ J, ∀ a, Measurable (N a j)) (hx : ∀ j ∈ J, Measurable (Z j))
    (hc : 0 ≤ C) (hm : ShiftMoment μ U C) (hU : Measurable U) (hF : UnitTest μ F)
    (he : ∑ j ∈ J, √(mismatch μ N U Z j) ≤ D) :
    ∃ A B' : ℕ → (ι → ℤ) → ℂ,
      (∀ j x, weightedLaw μ F (Z j) x - weightedLaw μ F (liftN N j) x -
        (∑ a, (∫ ω, F ω * (U ω a : ℂ) ∂μ) * delta a (qC (fun i ↦ r i j)) x) =
          A j x + B' j x) ∧
      (∀ j x, x ∉ box (fun i ↦ r i j) (δ * j) → A j x = 0) ∧
      (∑ j ∈ J, boxCost r δ j (A j) ≤ centralConstant (Fintype.card ι) h δ C) ∧
      (∀ j ∈ J, Summable (B' j)) ∧
      ∑ j ∈ J, √(∑' x, ‖B' j x‖) ≤ tailConstant (Fintype.card ι) C δ B D := by
  refine ⟨core μ r N F U δ, rest μ r N Z F U δ, ?_, ?_, ?_,
    hn.rest_bound hy hx hJ hδ hr hb hu hc hm hU hF he⟩
  · intro j x
    change atomR (fun a ↦ r a j) (Z j) (liftN N j) μ F U x = _
    rw [rest, add_sub_cancel]
  · intro j x hx
    simp [core,hx]
  exact (sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ ↦ boxCost_nonneg _ _ _ _)).trans
    (hn.core_bound ht hU hF hδ hs (hm.budget hU))

end
end
end PolynomialVisits
