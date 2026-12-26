module

public import PolynomialVisits.DegreeOne
public import PolynomialVisits.ResidueRoots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-! # Integral normalization preserves root counts away from the leading coefficient -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal Polynomial NumberField.RingOfIntegers
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {P F G : ℤ[X]} {p : ℕ}

theorem cast_nonzero_large {a : ℤ} (ha : a ≠ 0) (h : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  intro he
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp he
  have hu := Int.natAbs_dvd_natAbs.mpr ht
  rw [Int.natAbs_natCast] at hu
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hu)

theorem rho_normalization [Fact p.Prime] (hP : 0 < P.natDegree)
    (hl : (P.leadingCoeff : ZMod p) ≠ 0) :
    rho P p = rho P.integralNormalization p := by
  let c := (P.leadingCoeff:ZMod p)
  have hc : c ≠ 0 := hl
  have he (x : ZMod p) :
      c*x ∈ residueRoots P.integralNormalization p ↔ x ∈ residueRoots P p := by
    let f := Int.castRingHom (ZMod p)
    simp only [residueRoots,mem_filter,mem_univ,true_and,eval_map]
    change eval₂ f (f P.leadingCoeff*x) _ = 0 ↔ _
    rw [integralNormalization_eval₂_leadingCoeff_mul hP f x]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hc))
  rw [rho_eq,rho_eq]
  refine card_bij (fun x _ ↦ c*x) (fun x h ↦ (he x).mpr h)
    (fun _ _ _ _ ht ↦ mul_left_cancel₀ hc ht) ?_
  intro y hy
  exact ⟨c⁻¹*y,(he _).mp (by rwa [mul_inv_cancel_left₀ hc]), mul_inv_cancel_left₀ hc y⟩

theorem normalization_law (hP : 0 < P.natDegree)
    (h : PrimeLaw (rho P.integralNormalization) 1) : PrimeLaw (rho P) 1 := by
  refine h.congr ?_
  filter_upwards [eventually_gt_atTop P.leadingCoeff.natAbs] with p hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  exact (rho_normalization hP (cast_nonzero_large
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)) hp)).symm

end
end
end PolynomialVisits.IdealSums
