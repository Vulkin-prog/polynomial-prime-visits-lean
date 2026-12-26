module

public import PolynomialVisits.NormalizeRoots

/-! # Excluding common roots by the integer resultant -/

namespace PolynomialVisits.IdealSums
open Finset Filter Real NumberField Ideal Polynomial NumberField.RingOfIntegers
open scoped Classical Topology nonZeroDivisors

@[expose] public section
noncomputable section

variable {P F G : ℤ[X]} {p : ℕ}

theorem resultant_nonzero (h :
    IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    F.resultant G ≠ 0 := by
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h₁ := resultant_ne_zero _ _ h
  rw [natDegree_map_eq_of_injective hf,natDegree_map_eq_of_injective hf,
    resultant_map_map] at h₁
  exact fun e ↦ h₁ (by rw [e,map_zero])

theorem common_root_resultant (hnd : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0)
    {x : ℤ} (hf : (p:ℤ) ∣ F.eval x) (hg : (p:ℤ) ∣ G.eval x) :
    (p:ℤ) ∣ F.resultant G := by
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl hnd
  have ht := congrArg (eval x) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at ht
  rw [← ht]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

theorem no_common_root [NeZero p] (hnd : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0)
    (hp : ¬ (p:ℤ) ∣ F.resultant G) :
    Disjoint (residueRoots F p) (residueRoots G p) := by
  rw [disjoint_left]
  intro x hx hy
  have he : (((x.val:ℕ):ℤ):ZMod p) = x := by simp
  rw [← he,mem_residueRoots] at hx hy
  exact hp (common_root_resultant hnd hx hy)

theorem rho_mul [Fact p.Prime] (he : Disjoint (residueRoots F p) (residueRoots G p)) :
    rho (F*G) p = rho F p + rho G p := by
  have h : residueRoots (F*G) p = residueRoots F p ∪ residueRoots G p := by
    ext x
    simp [residueRoots]
  rw [rho_eq,rho_eq,rho_eq,h,card_union_of_disjoint he]

theorem constant_roots [NeZero p] (ha : P.natDegree = 0)
    (h : ((P.coeff 0):ZMod p) ≠ 0) : residueRoots P p = ∅ := by
  have he := eq_C_of_natDegree_eq_zero ha
  rw [he]
  ext x
  simp [residueRoots,h]

theorem eventually_empty_constant (ha : P.natDegree = 0) (hn : P ≠ 0) :
    ∀ᶠ p in atTop, ∀ [NeZero p], residueRoots P p = ∅ := by
  have h₁ : P.coeff 0 ≠ 0 := by
    intro h
    apply hn
    rw [eq_C_of_natDegree_eq_zero ha,h,map_zero]
  filter_upwards [eventually_gt_atTop (P.coeff 0).natAbs] with p hp
  intro
  exact constant_roots ha (cast_nonzero_large h₁ hp)

theorem rho_eventual_add (hh : F ≠ 0)
    (h : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    ∀ᶠ p in atTop, p.Prime → rho F p + rho G p = rho (F*G) p := by
  by_cases hd : F.natDegree = 0
  · filter_upwards [eventually_empty_constant hd hh] with p hp
    intro ht
    let : Fact p.Prime := ⟨ht⟩
    exact (rho_mul (by rw [hp];simp)).symm
  filter_upwards [eventually_gt_atTop (F.resultant G).natAbs] with p hp
  intro ht
  let : Fact p.Prime := ⟨ht⟩
  have hn := cast_nonzero_large (resultant_nonzero h) hp
  exact (rho_mul (no_common_root (.inl hd) (fun hdv ↦ hn
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdv)))).symm

end
end
end PolynomialVisits.IdealSums
