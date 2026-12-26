module

public import PolynomialVisits.Counts
public import PolynomialVisits.Chaos

/-! # The weighted Charlier estimate (Lemma 6.1)

This file takes the two-time Poisson assumptions at face value. It does
not assume any version of Charlier orthogonality or the Bessel estimate.
-/

namespace PolynomialVisits
open MeasureTheory Finset
open scoped NNReal InnerProductSpace

@[expose] public section
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → ℂ} {f g : Ω → ℝ}

/-- Embed a real function into complex `L²`. Values outside the domain
of the embedding are used only outside the time interval under study. -/
def realVector (μ : Measure Ω) (f : Ω → ℝ) : Lp ℂ 2 μ := by
  classical
  exact if hf : MemLp f 2 μ then (hf.ofReal (K := ℂ)).toLp _ else 0

theorem realVector_ae (hf : MemLp f 2 μ) :
    (↑(realVector μ f) : Ω → ℂ) =ᵐ[μ] fun ω ↦ (f ω : ℂ) := by
  classical
  rw [realVector, dite_eq_left hf]
  exact MemLp.coeFn_toLp _

theorem realVector_inner (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪realVector μ f, realVector μ g⟫_ℂ = ((∫ ω, f ω * g ω ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realVector_ae hf, realVector_ae hg] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

theorem realVector_coeff (hf : MemLp f 2 μ) (hF : MemLp F 2 μ) :
    ⟪realVector μ f, hF.toLp F⟫_ℂ = ∫ ω, F ω * (f ω : ℂ) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realVector_ae hf, hF.coeFn_toLp] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]

theorem norm_sq_toLp (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ ^ 2 = ∫ ω, ‖F ω‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hF.toLp F)).symm.trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with ω he
  rw [he, Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (F ω)

namespace Counts

variable [Fintype ι] [IsProbabilityMeasure μ]
  {r : ι → ℕ → ℝ≥0} {N : ι → ℕ → Ω → ℕ} {L M h : ℕ}
  (hn : Counts μ r N L M) (ht : Rates (fun a i ↦ (r a i : ℝ)) L M h)

include hn ht

theorem gram :
    CharlierGram (fun a i ↦ (r a i : ℝ)) L M (fun i α ↦ realVector μ (polyAt r N i α)) := by
  constructor
  · intro i hi j hj α
    rw [realVector_inner (hn.memLp ht hi _) (hn.memLp ht hj _), hn.same ht hi hj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (corr_nonneg _ _ _ _)]
  · intro i hi j hj α β hne
    rw [realVector_inner (hn.memLp ht hi _) (hn.memLp ht hj _), hn.other ht hi hj α β hne,
      Complex.ofReal_zero]

/-- Summability in each row. -/
theorem summable (hF : MemLp F 2 μ) {i : ℕ} (hi : i ∈ Icc L M) :
    Summable fun α ↦ chaosWeight α i * ‖∫ ω, F ω * (polyAt r N i α ω : ℂ) ∂μ‖ ^ 2 := by
  have he := chaos_summable ht (hn.gram ht) (hF.toLp F) hi
  simp_rw [realVector_coeff (hn.memLp ht hi _) hF] at he
  exact he

/-- Lemma 6.1, with constant `8h`. The term at `α = 0` vanishes by definition. -/
theorem chaos (hF : MemLp F 2 μ) :
    ∑ i ∈ Icc L M, ∑' α, chaosWeight α i * ‖∫ ω, F ω * (polyAt r N i α ω : ℂ) ∂μ‖ ^ 2 ≤
      8 * h * (∫ ω, ‖F ω‖ ^ 2 ∂μ) := by
  rw [← norm_sq_toLp hF]
  refine le_trans (le_of_eq ?_) (chaos_of_gram ht (hn.gram ht) (hF.toLp F))
  refine sum_congr rfl fun i hi ↦ tsum_congr fun α ↦ ?_
  rw [realVector_coeff (hn.memLp ht hi α) hF]

end Counts
end
end
end PolynomialVisits
