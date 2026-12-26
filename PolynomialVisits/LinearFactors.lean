module

public import PolynomialVisits.DegreeOne
public import PolynomialVisits.ResidueRoots
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-! # Counting degree-one primes by the roots of an integral minimum polynomial -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal Polynomial NumberField.RingOfIntegers
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
  {p q n : ℕ} {I J : Ideal (𝓞 K)}
variable {θ : 𝓞 K}

omit [NumberField K] in
theorem root_iff_linear [Fact p.Prime] {a : ZMod p} :
    a ∈ residueRoots (minpoly ℤ θ) p ↔ X - C a ∈ monicFactorsMod θ p := by
  rw [mem_monicFactorsMod_iff, and_iff_right (irreducible_X_sub_C a),
    and_iff_right (monic_X_sub_C a), dvd_iff_isRoot, IsRoot.def,residueRoots,mem_filter,
    and_iff_right (mem_univ _)]

omit [NumberField K] in
theorem rho_linear [Fact p.Prime] (θ : 𝓞 K) :
    rho (minpoly ℤ θ) p =
      ((monicFactorsMod θ p).filter (fun Q ↦ Q.natDegree = 1)).card := by
  rw [rho_eq]
  refine card_bij (fun a _ ↦ X - C a) (fun a ha ↦ mem_filter.mpr
    ⟨root_iff_linear.mp ha,natDegree_X_sub_C a⟩) ?_ ?_
  · intro a _ b _ he
    exact C_injective (sub_right_injective he)
  · intro Q hQ
    obtain ⟨hQ,hd⟩ := mem_filter.mp hQ
    have hm := (mem_monicFactorsMod_iff.mp hQ).2.1
    have he : X - C (-Q.coeff 0) = Q := by
      rw [map_neg,sub_neg_eq_add]
      exact (hm.eq_X_add_C hd).symm
    exact ⟨_, root_iff_linear.mpr (he.symm ▸ hQ),he⟩

theorem degreeOne_eq_rho [Fact p.Prime] (h : ¬p ∣ exponent θ) :
    degreeOne K p = rho (minpoly ℤ θ) p := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod h
  have he (Q : (span {(p:ℤ)}).primesOver (𝓞 K)) :
      Q.val.inertiaDeg ℤ = (e Q).val.natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply h Q
  rw [rho_linear,degreeOne]
  refine card_bij (fun I hi ↦
    (e ⟨I,mem_overPrime.mp (mem_filter.mp hi).1⟩).val) ?_ ?_ ?_
  · intro I hi
    let P : (span {(p:ℤ)}).primesOver (𝓞 K) :=
      ⟨I,mem_overPrime.mp (mem_filter.mp hi).1⟩
    exact mem_filter.mpr ⟨(e P).property,(he P).symm.trans (mem_filter.mp hi).2⟩
  · intro I _ J _ h'
    exact congrArg Subtype.val (e.injective (Subtype.ext h'))
  · intro Q hQ
    let R : monicFactorsMod θ p := ⟨Q,(mem_filter.mp hQ).1⟩
    let P := e.symm R
    have h₁ : (e P).val = Q := congrArg Subtype.val (e.apply_symm_apply R)
    exact ⟨P.val,mem_filter.mpr ⟨mem_overPrime.mpr P.property,
      (he P).trans ((congrArg natDegree h₁).trans (mem_filter.mp hQ).2)⟩,h₁⟩

end
end
end PolynomialVisits.IdealSums
