module

public import PolynomialVisits.Expansion

/-! # Completeness in the law of the count vector

No hypothesis on the probability space beyond the count laws is needed.
In particular, this conclusion does not assert density in unrelated noise.
-/

namespace PolynomialVisits
open MeasureTheory Finset
open scoped NNReal InnerProductSpace

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h i : ℕ}

/-- A square integrable function of the observations with every Charlier
coefficient zero must vanish pointwise, since all cells have positive mass. -/
theorem Counts.complete (hn : Counts μ r N L M)
    (ht : Rates (fun a j ↦ (r a j : ℝ)) L M h) (hi : i ∈ Icc L M)
    (g : (ι → ℕ) → ℂ) (hg : MemLp (fun ω ↦ g (fun a ↦ N a i ω)) 2 μ)
    (ho : ∀ α, (∫ ω, g (fun a ↦ N a i ω) * (polyAt r N i α ω : ℂ) ∂μ) = 0) :
    ∀ x, g x = 0 := by
  intro x
  have he := expand_of_diagonal (hn.orthonormal hi ht) (hn.cell_parseval hi ht x) (hg.toLp _)
  have he' : ⟪cellVector μ N i x, hg.toLp _⟫_ℂ = 0 := by
    refine he.unique (hasSum_zero.congr_fun ?_)
    intro α
    rw [basisAt, realVector_coeff (hn.memLp ht hi _) hg, ho, zero_mul]
  have hi' : (∫ ω, cellAt N i x ω ∂μ) = poissonWeight (fun a ↦ r a i) x := by
    simpa only [mul_one] using hn.cell_int hi x (fun _ ↦ 1)
  have hf (ω : Ω) : g (fun a ↦ N a i ω) * (cellAt N i x ω : ℂ) =
      g x * (cellAt N i x ω : ℂ) := by
    unfold cellAt cell
    split
    next heq => rw [heq]
    next => simp
  rw [cellVector, realVector_coeff (hn.cell_L2 hi _) hg] at he'
  simp_rw [hf] at he'
  rw [integral_const_mul, integral_complex_ofReal, hi'] at he'
  exact (mul_eq_zero.mp he').resolve_right (Complex.ofReal_ne_zero.mpr
    (poissonWeight_pos (fun a ↦ ht.pos a i hi) x).ne')

end
end
end PolynomialVisits
