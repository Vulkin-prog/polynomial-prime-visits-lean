module

public import PolynomialVisits.RootField
public import PolynomialVisits.DisjointFactors

/-! # The second estimate in (localfacts) for all separable integer polynomials -/

namespace PolynomialVisits
open Finset Filter Real Polynomial UniqueFactorizationMonoid IdealSums
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {P F G : ℤ[X]} {p : ℕ}

/-- Multiplicity and distinct-factor conventions agree by separability. -/
def factorCount (P : ℤ[X]) : ℕ :=
  (normalizedFactors (P.map (Int.castRingHom ℚ))).card

theorem factorCount_distinct (h : (P.map (Int.castRingHom ℚ)).Separable) :
    factorCount P = (normalizedFactors (P.map (Int.castRingHom ℚ))).toFinset.card := by
  exact (Multiset.toFinset_card_of_nodup
    ((squarefree_iff_nodup_normalizedFactors h.ne_zero).mp h.squarefree)).symm

theorem factorCount_pos (hd : 0 < P.natDegree) : 0 < factorCount P := by
  have hc : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hn := (Polynomial.map_ne_zero_iff hc).mpr (ne_zero_of_natDegree_gt hd)
  rw [factorCount,Nat.pos_iff_ne_zero,Ne,Multiset.card_eq_zero,normalizedFactors_eq_zero_iff hn]
  intro hu
  exact hd.ne' ((natDegree_map_eq_of_injective hc _).symm.trans (natDegree_eq_zero_of_isUnit hu))

theorem factorCount_mul (hf : F ≠ 0) (hg : G ≠ 0) :
    factorCount (F*G) = factorCount F + factorCount G := by
  have hc : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [factorCount,Polynomial.map_mul,normalizedFactors_mul
    ((Polynomial.map_ne_zero_iff hc).mpr hf) ((Polynomial.map_ne_zero_iff hc).mpr hg),Multiset.card_add]
  rfl

theorem factorCount_constant (hp : P ≠ 0) (hd : P.natDegree = 0) :
    factorCount P = 0 := by
  have hc : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h : IsUnit (P.map (Int.castRingHom ℚ)) := by
    rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree ((Polynomial.map_ne_zero_iff hc).mpr hp),
      natDegree_map_eq_of_injective hc,hd,Nat.cast_zero]
  rw [factorCount,normalizedFactors_of_isUnit h,Multiset.card_zero]

theorem constant_law (hp : P ≠ 0) (hd : P.natDegree = 0) :
    PrimeLaw (rho P) (factorCount P) := by
  rw [factorCount_constant hp hd]
  refine PrimeLaw.zero.congr ?_
  filter_upwards [eventually_empty_constant hd hp] with p he
  intro ht
  let : Fact p.Prime := ⟨ht⟩
  rw [rho_eq,he,card_empty]

theorem prime_law (hp : Prime P) : PrimeLaw (rho P) (factorCount P) := by
  by_cases hd : P.natDegree = 0
  · exact constant_law hp.ne_zero hd
  have hi := hp.irreducible
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hi.isPrimitive hd)).mp hi
  rw [factorCount,normalizedFactors_irreducible hq,Multiset.card_singleton]
  exact irreducible_law hq

theorem factor_law (P : ℤ[X]) :
    (P.map (Int.castRingHom ℚ)).Separable → PrimeLaw (rho P) (factorCount P) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro h
    exact (h.ne_zero (by simp)).elim
  | h₂ P hu =>
    exact fun _ ↦ constant_law hu.ne_zero (natDegree_eq_zero_of_isUnit hu)
  | h₃ G F hg hf ih =>
    intro h
    rw [Polynomial.map_mul] at h
    rw [factorCount_mul hf.ne_zero hg]
    exact ((prime_law hf).add (ih h.of_mul_right)).congr (rho_eventual_add hf.ne_zero h.isCoprime)

theorem polynomial_mertens (h : (P.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℝ, ∀ y : ℝ, 3/2 ≤ y →
      |(∑ p ∈ ⌊y⌋₊.primesLE, (rho P p:ℝ) / p) -
        factorCount P * log (log y)| ≤ C := by
  simpa only [div_eq_mul_inv, PrimeLaw, primeMass] using factor_law P h

end
end
end PolynomialVisits
