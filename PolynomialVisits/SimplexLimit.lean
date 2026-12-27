module

public import PolynomialVisits.GapVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits valid for every bounded integrand on the positive gap simplex -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {q d i j T : ℕ} {g : Fin q → ℕ} {x : Fin q → ℝ}
    {f : (Fin q → ℕ) → ℝ} {a : ℕ → ℝ → ℕ} {b c : ℕ → ℝ} {C : ℝ}
variable {α : Type*} {l : Filter α} {n : α → ℕ} {F : α → (Fin q → ℕ) → ℝ}
    {S : Set (Fin q → ℝ)} {A : ℝ}

theorem Region.weighted_limit (H : Region d q a c S) [l.IsCountablyGenerated]
    (hn : Tendsto n l atTop) (hC : 0 ≤ C)
    (hf : ∀ᶠ z in l, ∀ g ∈ simplex q (n z), |F z g| ≤ C)
    (G : (Fin q → ℝ) → ℝ)
    (h : ∀ᵐ x ∂volume, x ∈ S →
      Tendsto (fun z ↦ F z (a (n z) ∘ x)) l (𝓝 (G x))) :
    Tendsto (fun z ↦ sumOnGaps d (n z) (F z) / (duration d (n z))^q) l
      (𝓝 (∫ x in S, G x)) := by
  rw [← integral_indicator H.meas_set]
  refine H.toMesh.sum_limit hn hC hf ?_
  filter_upwards [h,ae_coordinates q] with x hx hne
  by_cases hs : x ∈ S
  · rw [Set.indicator_of_mem hs]
    exact H.toMesh.inside_limit hn (hn.eventually (H.inside hs)) (H.diverge hs hne) (hx hs)
  · rw [Set.indicator_of_notMem hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with z hz
    exact (ite_eq_right (H.outside hs hne hz)).symm

theorem has_region (hd : d = 1 ∨ d = 2) (q : ℕ) :
    ∃ a c S, Region d q a c S := by
  rcases hd with rfl|rfl
  · exact ⟨_,_,_,square_region q⟩
  · exact ⟨_,_,_,log_region q⟩

/-- Only the behavior when *all* gaps diverge is needed. There is no uniform
lower cutoff on the ratios of different gaps. -/
theorem simplex_limit [l.IsCountablyGenerated] (hd : d = 1 ∨ d = 2)
    (hn : Tendsto n l atTop) (hC : 0 ≤ C)
    (hf : ∀ᶠ z in l, ∀ g ∈ simplex q (n z), |F z g| ≤ C)
    (h : ∀ g : α → Fin q → ℕ, (∀ᶠ z in l, g z ∈ simplex q (n z)) →
      (∀ i, Tendsto (fun z ↦ g z i) l atTop) → Tendsto (fun z ↦ F z (g z)) l (𝓝 A)) :
    Tendsto (fun z ↦ sumOnGaps d (n z) (F z) / (duration d (n z))^q) l
      (𝓝 (content d q * A)) := by
  obtain ⟨a,c,S,H⟩ := has_region hd q
  have he : (∫ _x in S, A) = content d q * A := by
    rw [setIntegral_const,H.vol,smul_eq_mul]
  rw [← he]
  refine H.weighted_limit hn hC hf (fun _ ↦ A) ?_
  filter_upwards [ae_coordinates q] with x hx
  intro hs
  exact h (fun z ↦ a (n z) ∘ x) (hn.eventually (H.inside hs))
    fun i ↦ (H.diverge hs hx i).comp hn

theorem simplex_mass (hd : d = 1 ∨ d = 2) (q : ℕ) :
    Tendsto (fun T ↦ (∑ g ∈ simplex q T, ∏ i, (1 / atomScale d (g i))) /
      (duration d T)^q) atTop (𝓝 (content d q)) := by
  have h := simplex_limit (q := q) hd tendsto_id (C := 1) zero_le_one
    (F := fun _ _ ↦ 1) (Eventually.of_forall fun _ _ _ ↦ by simp)
    (A := 1) (fun _ _ _ ↦ tendsto_const_nhds)
  simpa only [sumOnGaps,id,one_mul,mul_one] using h

theorem mass_order_one (d T : ℕ) :
    (∑ g ∈ simplex 1 T, ∏ i, (1 / atomScale d (g i))) = visitMass d T := by
  rw [visitMass_eq]
  refine sum_bij' (fun g _ ↦ g 0) (fun i _ (_ : Fin 1) ↦ i) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    exact mem_tuples.mp (mem_filter.mp hg).1 0
  · intro i hi
    exact mem_simplex.mpr ⟨fun _ ↦ (mem_Icc.mp hi).1,by simpa using (mem_Icc.mp hi).2⟩
  · intro g _
    funext j
    rw [Subsingleton.elim j 0]
  · intro i _
    rfl
  · intro g _
    simp

theorem mass_asymptotic (hd : d = 1 ∨ d = 2) :
    Tendsto (fun T ↦ visitMass d T / duration d T) atTop (𝓝 (content d 1)) := by
  simpa only [mass_order_one,pow_one] using simplex_mass hd 1

theorem mass_top (hd : d = 1 ∨ d = 2) : Tendsto (visitMass d) atTop atTop := by
  have he := (mass_asymptotic hd).pos_mul_atTop (content_pos ..) (duration_top d)
  exact he.congr' ((eventually_gt_atTop 0).mono fun _ ht ↦
    div_mul_cancel₀ _ (duration_pos _ ht).ne')

end Occupation

end
end
end PolynomialVisits
