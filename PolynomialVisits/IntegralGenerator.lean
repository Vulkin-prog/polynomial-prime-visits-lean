module

public import PolynomialVisits.LinearFactors
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Adjoin.PowerBasis

/-! # The conductor exponent of an integral primitive element is nonzero -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal Polynomial NumberField.RingOfIntegers
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}
variable {θ : 𝓞 K}

open Algebra

theorem num_mem_conductor (B : PowerBasis ℚ K)
    (he : algebraMap (𝓞 K) K θ = B.gen) :
    (Algebra.discr ℚ B.basis).num ∈ under ℤ (conductor ℤ θ) := by
  let d := Algebra.discr ℚ B.basis
  have hint : IsIntegral ℤ B.gen := he ▸ θ.isIntegral.algebraMap
  apply mem_conductor_iff.mpr
  intro b
  let z := algebraMap (𝓞 K) K b
  have hz : IsIntegral ℤ z := b.isIntegral.algebraMap
  have h₁ := discr_mul_isIntegral_mem_adjoin ℚ (B := B) hint hz
  have h₂ : (d.num:ℚ) • z ∈ Algebra.adjoin ℤ ({B.gen} : Set K) := by
    rw [← Rat.den_mul_eq_num,mul_smul,Nat.cast_smul_eq_nsmul]
    exact nsmul_mem h₁ d.den
  rw [← he] at h₂
  obtain ⟨P,hP⟩ := Algebra.adjoin_mem_exists_aeval ℤ _ h₂
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨P, RingOfIntegers.coe_injective ?_⟩
  change algebraMap (𝓞 K) K (aeval θ P) = _
  rw [← aeval_algebraMap_apply,hP,map_mul]
  simp [Algebra.smul_def,z,d]

theorem exponent_nonzero (B : PowerBasis ℚ K)
    (he : algebraMap (𝓞 K) K θ = B.gen) : exponent θ ≠ 0 := by
  intro hn
  have hs := num_mem_conductor B he
  rw [absNorm_eq_zero_iff.mp hn,Ideal.mem_bot] at hs
  exact (Rat.num_ne_zero.mpr (discr_isUnit_of_basis ℚ B.basis).ne_zero) hs

theorem generator_mertens (B : PowerBasis ℚ K)
    (he : algebraMap (𝓞 K) K θ = B.gen) : PrimeLaw (rho (minpoly ℤ θ)) 1 := by
  refine (degreeOne_mertens K).congr ?_
  filter_upwards [eventually_gt_atTop (exponent θ)] with p hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  exact degreeOne_eq_rho fun hd ↦ hp.not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (exponent_nonzero B he)) hd)

end
end
end PolynomialVisits.IdealSums
