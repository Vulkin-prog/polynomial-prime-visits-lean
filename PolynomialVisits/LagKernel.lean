module

public import PolynomialVisits.VisitWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparable-time part of each visit covariance row -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {d j l n M : ℕ} {S : Finset ℕ} {C K : ℝ}

def lag (j l : ℕ) := (j-l)+(l-j)

def lagKernel (d j l : ℕ) :=
  if l ≤ 2*j then 1 / atomScale d (lag j l + 1) / visitMass d j else 0

theorem lagKernel_nonneg (d j l : ℕ) : 0 ≤ lagKernel d j l := by
  unfold lagKernel
  split
  · exact div_nonneg (div_nonneg zero_le_one (atomScale_nonneg _ _)) (visitMass_nonneg _ _)
  · exact le_rfl

theorem lag_subrow (d : ℕ) (hj : 0 < j) (hs : ∀ l ∈ S, l ≤ 2*j)
    (hi : Set.InjOn (lag j) ↑S) :
    ∑ l ∈ S, 1 / atomScale d (lag j l+1) / visitMass d j ≤ 2 := by
  rw [← sum_div,div_le_iff₀ (visitMass_pos d hj)]
  refine le_trans ?_ (visitMass_double d j)
  exact sum_le_sum_of_injOn (lag j) hi (by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have := hs l hl
    apply mem_range.mpr
    unfold lag
    omega) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ div_nonneg zero_le_one (atomScale_nonneg _ _))

theorem lag_row (d : ℕ) (hj : 0 < j) (S : Finset ℕ) :
    ∑ l ∈ S, lagKernel d j l ≤ 4 := by
  unfold lagKernel
  rw [← sum_filter]
  let T := S.filter fun l ↦ l ≤ 2*j
  have hh (l) (hl : l ∈ T) := (mem_filter.mp hl).2
  rw [← sum_filter_add_sum_filter_not T (fun l ↦ l ≤ j),show (4:ℝ) = 2+2 by norm_num]
  refine add_le_add (lag_subrow d hj (fun l hl ↦ hh l (mem_filter.mp hl).1) ?_)
    (lag_subrow d hj (fun l hl ↦ hh l (mem_filter.mp hl).1) ?_)
  · intro l hl k hk he
    have := (mem_filter.mp hl).2
    have := (mem_filter.mp hk).2
    unfold lag at he
    omega
  · intro l hl k hk he
    have := (mem_filter.mp hl).2
    have := (mem_filter.mp hk).2
    unfold lag at he
    omega

end
end
end PolynomialVisits
