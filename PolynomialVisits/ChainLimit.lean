module

public import PolynomialVisits.SimplexLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Asymptotic products of transition masses on an ordered grid -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {α : Type*} {l : Filter α} {n i j : α → ℕ} {d q T : ℕ} {g : Fin q → ℕ}
    {f : α → ℕ → ℕ → ℝ} {K A : ℝ}

def edgeProduct (d : ℕ) (f : ℕ → ℕ → ℝ) (g : Fin q → ℕ) :=
  ∏ i, atomScale d (g i) * f (prior (arrival g) i) (arrival g i)

theorem edge_sum (d T q : ℕ) (f : ℕ → ℕ → ℝ) :
    sumOnGaps (q := q) d T (edgeProduct d f) =
      ∑ g ∈ simplex q T, ∏ i, f (prior (arrival g) i) (arrival g i) := by
  refine sum_congr rfl fun g hg ↦ ?_
  rw [edgeProduct,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hp := scale_pos_time (d := d) ((mem_simplex.mp hg).1 i)
  field_simp

theorem gap_endpoints (hg : g ∈ simplex q T) (i : Fin q) :
    prior (arrival g) i < arrival g i ∧ arrival g i ≤ T ∧
      arrival g i - prior (arrival g) i = g i := by
  obtain ⟨hp,hm⟩ := mem_ordered.mp (arrival_mem hg)
  exact ⟨prior_lt hm (fun j ↦ (hp j).1) i,(hp i).2,congrFun (gaps_arrival g) i⟩

/-- The diagonal-free moment limit, for any family of transition arrays. -/
theorem chain_limit [l.IsCountablyGenerated] (hd : d = 1 ∨ d = 2)
    (hn : Tendsto n l atTop) (hK : 0 ≤ K)
    (hb : ∀ᶠ z in l, ∀ i j : ℕ, i < j → j ≤ n z → |atomScale d (j-i) * f z i j| ≤ K)
    (hf : ∀ i j : α → ℕ, (∀ᶠ z in l, i z < j z ∧ j z ≤ n z) →
      Tendsto (fun z ↦ j z - i z) l atTop →
      Tendsto (fun z ↦ atomScale d (j z-i z) * f z (i z) (j z)) l (𝓝 A))
    (q : ℕ) :
    Tendsto (fun z ↦ (∑ g ∈ simplex q (n z),
        ∏ i, f z (prior (arrival g) i) (arrival g i)) / (duration d (n z))^q)
      l (𝓝 (content d q * A^q)) := by
  simp_rw [← edge_sum d]
  refine simplex_limit hd hn (pow_nonneg hK q) ?_ ?_
  · filter_upwards [hb] with z hz
    intro g hg
    rw [edgeProduct,abs_prod]
    have h (i : Fin q) : |atomScale d (g i) * f z (prior (arrival g) i) (arrival g i)| ≤ K := by
      obtain ⟨ha,hb',he⟩ := gap_endpoints hg i
      rw [← he]
      exact hz _ _ ha hb'
    simpa using prod_le_prod₀ (s := univ) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ h i)
  · intro g hg ht
    have hi (i : Fin q) : Tendsto (fun z ↦ atomScale d (g z i) *
        f z (prior (arrival (g z)) i) (arrival (g z) i)) l (𝓝 A) := by
      have hh := hg.mono fun _ hz ↦ gap_endpoints hz i
      have h := hf (fun z ↦ prior (arrival (g z)) i) (fun z ↦ arrival (g z) i)
        (hh.mono fun _ h' ↦ ⟨h'.1,h'.2.1⟩)
        ((ht i).congr' (hh.mono fun _ h' ↦ h'.2.2.symm))
      refine h.congr' ?_
      filter_upwards [hh] with z hz
      rw [hz.2.2]
    simpa [edgeProduct] using tendsto_finsetProd univ fun i _ ↦ hi i

end Occupation

end
end
end PolynomialVisits
