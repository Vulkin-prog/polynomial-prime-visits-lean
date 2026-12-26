module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Integer coordinates on a finitely generated subgroup of a rational space -/

namespace PolynomialVisits
open Finset Filter
open scoped Classical

@[expose] public section
noncomputable section

universe u v w z

variable {ι : Type u} [Fintype ι] {V : Type v} [AddCommGroup V] [Module ℚ V]
variable {κ : Type w} [Fintype κ] {I : Type z} {J : I → Type u}

open Module Submodule

def imageSpace (f : (ι → ℤ) →+ V) := span ℚ (Set.range f)

omit [Fintype ι] in
theorem image_mem (f : (ι → ℤ) →+ V) (x) : f x ∈ imageSpace f :=
  subset_span (Set.mem_range_self x)

theorem image_coordinates (f : (ι → ℤ) →+ V) :
    ∃ (d : ℕ) (g : (ι → ℤ) →+ (Fin d → ℤ)),
      Function.Surjective g ∧ finrank ℚ (imageSpace f) ≤ d ∧
      ∀ x y, f x = f y → g x = g y := by
  let L := f.toIntLinearMap
  let W := LinearMap.range L
  let d := finrank ℤ W
  have : Module.Finite ℤ W := Module.Finite.of_fg (fg_range L)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.IsTorsionFree ℤ W := by infer_instance
  let e := (finBasis ℤ W).equivFun
  refine ⟨d,(e.toLinearMap.comp L.rangeRestrict).toAddMonoidHom,?_,?_,?_⟩
  · intro y
    obtain ⟨w,hw⟩ := e.surjective y
    obtain ⟨a,ha⟩ := w.2
    exact ⟨a,(congrArg e (show L.rangeRestrict a = w from Subtype.ext ha)).trans hw⟩
  · exact W.finrank_span_le_finrank (K := ℚ) (fg_range L)
  · intro x y he
    exact congrArg e (show L.rangeRestrict x = L.rangeRestrict y from Subtype.ext he)

def generating (S : Finset I) (f : ∀ i, (J i → ℤ) →+ V) :=
  ∀ W : Submodule ℚ V, (∀ i ∈ S, ∀ x, f i x ∈ W) → W = ⊤

def remaining (f : ∀ i, (J i → ℤ) →+ V) (i : I) (j : I) :=
  (imageSpace (f i)).mkQ.toAddMonoidHom.comp (f j)

theorem generating_step [DecidableEq I] {S : Finset I} {f : ∀ i, (J i → ℤ) →+ V}
    {i : I} (h : generating (insert i S) f) :
    generating S (remaining f i) := by
  let W := imageSpace (f i)
  intro U hu
  have he : U.comap W.mkQ = ⊤ := by
    refine h _ ?_
    intro j hj x
    change W.mkQ (f j x) ∈ U
    rcases mem_insert.mp hj with rfl | hj'
    · rw [show W.mkQ (f j x) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr (image_mem (f j) x)]
      exact U.zero_mem
    exact hu j hj' x
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  exact show x ∈ U.comap W.mkQ from by rw [he]; exact mem_top

end
end
end PolynomialVisits
