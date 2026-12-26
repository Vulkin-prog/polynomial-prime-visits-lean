module

public import PolynomialVisits.ProjectedUniform
public import PolynomialVisits.SteinAll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three uniform projected Poisson bounds with real time and arbitrary fixed lattice image -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}
variable {b : ι → ℝ} {D : ℝ}

variable [DecidableEq ι] {K : ℝ}

structure PoissonBounds (φ : (ι → ℤ) →+ (κ → ℤ)) (B D K : ℝ) : Prop where
  positive : 0 < K
  peak : ∀ {b t j}, LinearRange b t j B D → ∀ k,
    √j ^ Fintype.card κ * pushMass φ (qMass t) k ≤ K
  gradient : ∀ {b t j}, LinearRange b t j B D → ∀ w k,
    √j ^ Fintype.card κ * √j *
      |pushMass φ (qMass t) (k+w) - pushMass φ (qMass t) k| ≤ K * ‖w‖
  tail : ∀ {b t j}, LinearRange b t j B D → ∀ k,
    √j ^ Fintype.card κ * pushMass φ (qMass t) k ≤ K *
      exp (-(‖toRealVec k - j • realImage φ b‖ / (projectionSize φ * √j)))

/-- (pcmax), (pclip), (pctail) simultaneously. The same constant works
for every time, every choice of slopes in `[1,B]` and every bounded
perturbation of size `D`. -/
theorem poisson_bounds (hφ : Function.Surjective φ) (B D : ℝ) :
    ∃ K : ℝ, PoissonBounds φ B D K := by
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  let d := Fintype.card κ
  let r := Fintype.card ι
  let n := liftSize l
  let c₁ := peakPrice r d n (1/2) D
  let c₂ := lipPrice r d n B D
  let c₃ := tailMaxPrice r d n B D
  let K := max (max 1 c₁) (max c₂ c₃)
  have he : c₁ ≤ K := le_max_of_le_left (le_max_right _ _)
  have hg : c₂ ≤ K := le_max_of_le_right (le_max_left _ _)
  have ht : c₃ ≤ K := le_max_of_le_right (le_max_right _ _)
  exact ⟨K,lt_of_lt_of_le zero_lt_one (le_max_of_le_left (le_max_left _ _)),
    fun h k ↦ (hl.uniform_max h k).trans he,fun h w k ↦
      (hl.uniform_gradient h w k).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)),
    fun h k ↦ (hl.pctail h k).trans (mul_le_mul_of_nonneg_right ht (exp_pos _).le)⟩

omit [DecidableEq κ] in
theorem PoissonBounds.probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ι → ℕ → Ω → ℕ} {r : ι → ℕ → ℝ≥0}
    {L M m : ℕ} (h : PoissonBounds φ B D K) (hn : Counts μ r N L M)
    (hj : m ∈ Icc L M) (hy : ∀ i, Measurable (N i m))
    (hr : LinearRange b (fun i ↦ r i m) m B D) (k : κ → ℤ) :
    atomScale (Fintype.card κ) m * μ.real {ω | φ (liftN N m ω) = k} ≤ K := by
  have he : qMass (fun i ↦ r i m) = fun x ↦ μ.real {ω | liftN N m ω = x} := by
    funext x
    have hh := congrFun (hn.poisson_law hj) x
    rw [qC, one_cell (liftN_measurable hy), Complex.ofReal_inj] at hh
    exact hh
  have hh := h.peak hr k
  rw [he,push_probability φ (liftN_measurable hy)] at hh
  exact hh

omit [DecidableEq κ] in
theorem PoissonBounds.atoms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℕ → Ω → ι → ℤ} {r : ι → ℕ → ℝ≥0}
    {J : Finset ℕ} {P : ℝ} (h : PoissonBounds φ B D K)
    (hr : ∀ m ∈ J, LinearRange b (fun i ↦ r i m) m B D)
    (hp : 0 ≤ P) (ha : ∀ m ∈ J, ∀ k, atomScale (Fintype.card κ) m *
      μ.real {ω | φ (Z m ω) = k} ≤ P) :
    Atoms μ r Z J φ (atomScale (Fintype.card κ)) P K :=
  ⟨fun _ _ ↦ atomScale_nonneg _ _,hp,h.positive.le,ha,fun m hm ↦ h.peak (hr m hm)⟩

end
end
end PolynomialVisits
