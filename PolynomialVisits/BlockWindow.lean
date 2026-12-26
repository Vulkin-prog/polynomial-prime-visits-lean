module

public import PolynomialVisits.UniformFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common range of regular times for every arithmetic block -/

namespace PolynomialVisits.Blocks
open Finset Filter Real Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
  (hg : grid S n M α) (he : admissible P s S A L α)
variable (G : Coupling P s v₀ N L M B)

def regular (S : Finset ℕ) (a : ℕ) (L α : ℝ) :=
  Valuations.core S a 1 (-1) L α

theorem regular_subset : regular S a L α ⊆ S := core_subset

include hg in
omit [Fintype I] [∀ i, Fintype (J i)] in
theorem grid.time (hj : j ∈ S) : (j:ℝ)+α ≤ M :=
  (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hg.2.2.2 hj)).2) α).trans hg.2.2.1

include hg in
omit [Fintype I] [∀ i, Fintype (J i)] in
theorem grid.smaller {S' : Finset ℕ} (h : S' ⊆ S) : grid S' n M α :=
  ⟨hg.1,hg.2.1,hg.2.2.1,h.trans hg.2.2.2⟩

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem eligible_regular : admissible P s (regular S a L α) 0 L α := by
  intro j hj i
  apply Or.inl
  have hh : relevant 1 (-1) L (j+α) := (mem_filter.mp hj).2.2
  exact hh.resolve_right (by simp)

include D hg in
theorem Prepared.main_range (m : ∀ i, J i → Bool) :
    Joint G.measure (rates P L B α) (arrivals J L M B α) (offsets P s L M B m)
      (actuals P s L M B α m) (start P c σ B) n (stride P c) (regular S (start P c σ B) L α)
      (1/8) (ceiling P + allowance P c) (moment J c σ B) (errors J c σ B 0) :=
  D.joint (hg.smaller regular_subset) eligible_regular G m (core_range hg.2.2.2)

include D hg in
omit [Fintype I] in
theorem Prepared.price [Nonempty I] {d : ℕ} (hd : 0 < d) :
    ∑ j ∈ S \ regular S a L α, inverseScale d j ≤ (a:ℝ) + 11 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact bad_scales (d := 1) (A := -1) (a := a)
    (D.data i).sample.regime.length (D.data i).sample.scale.log_length
    (D.samples i).cutoff hg.2.2.2 hg.2.2.1 hg.1 hg.2.1 hd

end
end
end PolynomialVisits.Blocks
