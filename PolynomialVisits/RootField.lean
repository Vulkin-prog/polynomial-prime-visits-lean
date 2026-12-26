module

public import PolynomialVisits.NormalizeRoots
public import PolynomialVisits.IntegralGenerator
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Realizing an integral normalization in the root field -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal Polynomial NumberField.RingOfIntegers
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {P F G : ℤ[X]} {p : ℕ}

variable {K : Type*} [Field K] [NumberField K]
open Algebra

theorem primitive_integral_law {R : ℤ[X]} (hm : R.Monic)
    (B : PowerBasis ℚ K) (hr : aeval B.gen R = 0)
    (hd : R.natDegree = Module.finrank ℚ K) : PrimeLaw (rho R) 1 := by
  have hint : IsIntegral ℤ B.gen := ⟨R,hm,hr⟩
  let θ : 𝓞 K := ⟨B.gen,hint⟩
  have he : algebraMap (𝓞 K) K θ = B.gen := rfl
  let f := algebraMap ℤ ℚ
  have hf : Function.Injective f := Int.cast_injective
  have h₁ : R.map f = minpoly ℚ B.gen := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic B.isIntegral_gen) (hm.map f)
      (minpoly.dvd ℚ _ ?_) ?_
    · exact (aeval_map_algebraMap ℚ _ R).trans hr
    · rw [natDegree_map_eq_of_injective hf,hd,B.finrank,B.natDegree_minpoly]
  have h₂ : R = minpoly ℤ θ := by
    apply Polynomial.map_injective f hf
    exact h₁.trans (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral)
  rw [h₂]
  exact generator_mertens B he

theorem root_field_law (hP : 0 < P.natDegree)
    (B : PowerBasis ℚ K) (hr : aeval B.gen P = 0)
    (hd : P.natDegree = Module.finrank ℚ K) : PrimeLaw (rho P) 1 := by
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  let c : ℚ := P.leadingCoeff
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr hl
  let a := c • B.gen
  have he : a = P.leadingCoeff • B.gen := Int.cast_smul_eq_zsmul ℚ _ _
  have ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := B)
    have h := (Algebra.adjoin ℚ ({a} : Set K)).smul_mem
      (Algebra.self_mem_adjoin_singleton ℚ a) c⁻¹
    change c⁻¹ • c • B.gen ∈ _ at h
    rwa [inv_smul_smul₀ hc] at h
  let B' := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ a) ht
  refine normalization_law hP (primitive_integral_law (monic_integralNormalization
    (ne_zero_of_natDegree_gt hP)) B' ?_ (natDegree_integralNormalization.trans hd))
  change aeval a _ = 0
  rw [he,integralNormalization_aeval_smul hP,hr,smul_zero]

theorem irreducible_law (hP : Irreducible (P.map (Int.castRingHom ℚ))) :
    PrimeLaw (rho P) 1 := by
  let f := P.map (Int.castRingHom ℚ)
  let : Fact (Irreducible f) := ⟨hP⟩
  let K := AdjoinRoot f
  let B := AdjoinRoot.powerBasis hP.ne_zero
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have ht : f.natDegree = P.natDegree := natDegree_map_eq_of_injective hf _
  let : NumberField K := NumberField.of_module_finite ℚ K
  refine root_field_law (ht ▸ hP.natDegree_pos) (K := K) B ?_ ?_
  · rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  · rw [B.finrank]
    exact ht.symm.trans (AdjoinRoot.powerBasis_dim hP.ne_zero).symm

end
end
end PolynomialVisits.IdealSums
