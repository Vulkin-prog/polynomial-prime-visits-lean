module

public import PolynomialVisits.ValuationCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonnegative sums on cofinal boxes and their finite products -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β κ ι : Type*}

theorem box_limit [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    {u : α → ℝ} {a : ℝ} {E : κ → Finset α}
    (hu : ∀ i, 0 ≤ u i) (hm : Monotone E) (he : ∀ T, ∃ k, T ⊆ E k)
    (ht : Tendsto (fun k ↦ ∑ i ∈ E k, u i) atTop (𝓝 a)) : HasSum u a := by
  have hh : Monotone (fun k ↦ ∑ i ∈ E k, u i) := fun _ _ h ↦
    sum_le_sum_of_subset_of_nonneg (hm h) (fun i _ _ ↦ hu i)
  have hl := isLUB_of_tendsto_atTop hh ht
  refine hasSum_of_isLUB_of_nonneg a hu ⟨?_,?_⟩
  · rintro _ ⟨S,rfl⟩
    obtain ⟨k,hk⟩ := he S
    exact (sum_le_sum_of_subset_of_nonneg hk (fun i _ _ ↦ hu i)).trans
      (hl.1 (Set.mem_range_self k))
  intro b hb
  apply hl.2
  rintro _ ⟨k,rfl⟩
  exact hb (Set.mem_range_self (E k))

variable [Fintype ι]

theorem pi_mass {u : ι → α → ℝ} {v : ι → ℝ}
    (hu : ∀ i x, 0 ≤ u i x) (h : ∀ i, HasSum (u i) (v i)) :
    HasSum (fun x : ι → α ↦ ∏ i, u i (x i)) (∏ i, v i) := by
  let E (T : Finset α) := Fintype.piFinset (fun _ : ι ↦ T)
  refine box_limit (E := E) (fun x ↦ prod_nonneg (fun i _ ↦ hu i _)) ?_ ?_ ?_
  · intro S T h x hx
    exact Fintype.mem_piFinset.mpr fun i ↦ h (Fintype.mem_piFinset.mp hx i)
  · intro V
    refine ⟨univ.biUnion (fun i : ι ↦ V.image (fun z ↦ z i)),fun x hx ↦ ?_⟩
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_biUnion.mpr
      ⟨i,mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩
  · have hh := tendsto_finsetProd (f := fun i T ↦ ∑ x ∈ T, u i x) univ
      (fun i _ ↦ show Tendsto _ atTop (𝓝 (v i)) from h i)
    exact hh.congr fun T ↦ prod_univ_sum (fun _ ↦ T) u

theorem finite_mass_le {u : ι → α → ℝ} (hu : ∀ i x, 0 ≤ u i x)
    (T : Finset (ι → α)) :
    ∑ x ∈ T, ∏ i, u i (x i) ≤ ∏ i, ∑ a ∈ T.image (fun z ↦ z i), u i a := by
  rw [prod_univ_sum (fun i ↦ T.image (fun z ↦ z i)) u]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Fintype.mem_piFinset.mpr
    (fun i ↦ mem_image.mpr ⟨x,hx,rfl⟩)) (fun x _ _ ↦ prod_nonneg fun i _ ↦ hu i _)

end
end
end PolynomialVisits.Valuations
