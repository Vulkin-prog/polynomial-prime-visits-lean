module

public import PolynomialVisits.Cells

/-! # Finite expansions and the centered cell variable in §6 -/

namespace PolynomialVisits
open MeasureTheory Finset Filter
open scoped NNReal InnerProductSpace Topology

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h i : ℕ} {F : Ω → ℂ}

/-- Poisson-weighted basis function. -/
def weightedPoly (t : ι → ℝ≥0) (α x : ι → ℕ) : ℂ :=
  ((poissonWeight t x * charlierProd t α x : ℝ) : ℂ)

/-- Finite expansion of a signed mass. -/
def synthesis (t : ι → ℝ≥0) (c : (ι → ℕ) → ℂ) (s : Finset (ι → ℕ)) (x : ι → ℕ) : ℂ :=
  ∑ α ∈ s, c α * weightedPoly t α x

/-- Centering removes the constant coefficient. -/
def coeff (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (i : ℕ) (α : ι → ℕ) : ℂ := by
  classical
  exact if α = 0 then 0 else ∫ ω, F ω * (polyAt r N i α ω : ℂ) ∂μ

def centered (μ : Measure Ω) (N : ι → ℕ → Ω → ℕ) (F : Ω → ℂ) (i : ℕ) (x : ι → ℕ) : ℂ :=
  ∫ ω, (F ω - ∫ u, F u ∂μ) * (cellAt N i x ω : ℂ) ∂μ

@[simp] theorem coeff_zero : coeff μ r N F i 0 = 0 := by simp [coeff]

theorem coeff_energy (μ : Measure Ω) (r : ι → ℕ → ℝ≥0) (N : ι → ℕ → Ω → ℕ)
    (F : Ω → ℂ) (i : ℕ) (α : ι → ℕ) :
    chaosWeight α i * ‖coeff μ r N F i α‖ ^ 2 =
      chaosWeight α i * ‖∫ ω, F ω * (polyAt r N i α ω : ℂ) ∂μ‖ ^ 2 := by
  by_cases ha : α = 0
  · subst α
    simp [chaosWeight]
  · simp [coeff, ha]

/-- Every relabeling by an injection preserves the finite Bessel bound. -/
def SynthesisBound (t : ι → ℝ≥0) : Prop :=
  ∀ (p : (ι → ℕ) → (ι → ℕ)), Function.Injective p →
  ∀ (s T : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ),
    ∑ x ∈ T, ‖∑ α ∈ s, c α * weightedPoly t (p α) x‖ ^ 2 / poissonWeight t x ≤
      ∑ α ∈ s, ‖c α‖ ^ 2

namespace Counts
variable [IsProbabilityMeasure μ] (hn : Counts μ r N L M) (hi : i ∈ Icc L M)
include hn hi

theorem centered_eq (hF : MemLp F 2 μ) (x : ι → ℕ) :
    centered μ N F i x = ⟪cellVector μ N i x, hF.toLp F⟫_ℂ -
      (∫ ω, F ω ∂μ) * (poissonWeight (fun a ↦ r a i) x : ℂ) := by
  have hc : MemLp (fun ω ↦ (cellAt N i x ω : ℂ)) 2 μ := (hn.cell_L2 hi x).ofReal (K := ℂ)
  have he : (∫ ω, cellAt N i x ω ∂μ) = poissonWeight (fun a ↦ r a i) x := by
    simpa only [mul_one] using hn.cell_int hi x (fun _ ↦ 1)
  have hf : Integrable (fun ω ↦ F ω * (cellAt N i x ω : ℂ)) μ := hF.integrable_mul hc
  unfold centered cellVector
  simp_rw [sub_mul]
  rw [integral_sub hf ((hc.integrable (by norm_num)).const_mul (∫ u, F u ∂μ)),
    integral_const_mul, integral_complex_ofReal, he, realVector_coeff (hn.cell_L2 hi x) hF]

variable (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h)
include ht

theorem synthesis_bound : SynthesisBound (fun a ↦ r a i) := by
  intro p hp s T c
  have hh := cells_bound ((hn.orthonormal hi ht).comp p hp) c s (cellVector μ N i) T
    (poissonWeight (fun a ↦ r a i)) (fun x _ ↦ poissonWeight_pos (fun a ↦ ht.pos a i hi) x)
    (fun x _ ↦ hn.cell_diag hi x) (by
      intro x _ y _ hne
      rw [hn.cell_inner hi]
      simp [cell, hne])
  simpa only [Function.comp_apply, hn.cell_coeff hi ht, weightedPoly] using hh

theorem centered_series (hF : MemLp F 2 μ) (x : ι → ℕ) :
    HasSum (fun α ↦ coeff μ r N F i α * weightedPoly (fun a ↦ r a i) α x)
      (centered μ N F i x) := by
  classical
  rw [hn.centered_eq hi hF]
  have he := expand_of_diagonal (hn.orthonormal hi ht) (hn.cell_parseval hi ht x) (hF.toLp F)
  refine (he.sub (hasSum_ite_eq (0 : ι → ℕ)
    ((∫ ω, F ω ∂μ) * (poissonWeight (fun a ↦ r a i) x : ℂ)))).congr_fun fun α ↦ ?_
  rw [hn.cell_coeff hi ht, basisAt, realVector_coeff (hn.memLp ht hi _) hF]
  by_cases ha : α = 0
  · subst α
    simp [polyAt, charlierProd]
  · simp [coeff, weightedPoly, ha]

theorem centered_limit (hF : MemLp F 2 μ) (x : ι → ℕ) :
    Tendsto (fun s ↦ synthesis (fun a ↦ r a i) (coeff μ r N F i) s x)
      atTop (𝓝 (centered μ N F i x)) :=
  hn.centered_series hi ht hF x

end Counts
end
end
end PolynomialVisits
