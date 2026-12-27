module

public import PolynomialVisits.RegularModel
public import PolynomialVisits.BlockLevel
public import PolynomialVisits.LevelDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discarding paths with many discrepancies at either endpoint law -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}
variable [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I]
  {C E : ℝ} {k : ℕ → ℤ} {b : ℤ}
variable (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T+(n-1:ℕ) ≤ M)
  (hc : Covered P s (observed L (T+(n-1:ℕ)) B) A)
variable {r : ∀ i, PolynomialVisits.Row (J i)} {x : ℝ}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  (hs : WeightedScheme (Pair J L M B) φ₁ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hz : threshold J c σ B 0 (1/4) ≤ T)

include D in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Prepared.normalized (t : ℝ) (m : ∀ i, J i → Bool) :
    fullK P s L M B t m 0 = 0 := by
  obtain ⟨G'⟩ := D.coupling
  have he : G'.coupled = fun z ↦ G'.coupled z * exp (-(fullK P s L M B t m 0)) := by
    funext z
    have hh := G'.tilt_formula t m 0 false z
    rwa [D.tilt_zero, dotProduct_zero,zero_sub] at hh
  have hh := congrArg (fun f : Plans J L M B → ℝ ↦ ∑' z, f z) he
  simp only [tsum_mul_right,G'.coupled_mass.tsum_eq,one_mul] at hh
  exact neg_eq_zero.mp (exp_injective (hh.symm.trans exp_zero.symm))

def tailPrice {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (σ B : ℝ) :=
  |localFee (r := r) c l Unit σ B 0 (1/4) 0|

include D ht' hs hl hz in
theorem Prepared.level_tail (hi : i < n) (hx : 0 ≤ x) (hx' : x ≤ T^2)
    (m : ∀ i, J i → Bool) (side : Bool) (u : ℤ) :
    √(T+i)*G.pathLaw.real
      {z | scalarPath P s L M B T m φ₁ side i z = u ∧ x ≤ totalD P s L M B z} ≤
      tailPrice (r := r) c l σ B * loss (jointRate J σ B) x := by
  have he : angle φ₁ 0 = 0 := by ext; simp [angle]
  have hI : Inside L (T+i) (joinBlocks m) (angle φ₁ 0) 0 (1/4) := he.symm ▸ inside_zero ..
  have hh : 0 ≤ T := by
    have hy := (threshold_base ..).trans hz
    exact (by norm_num : (0:ℝ) ≤ 32).trans ((le_max_left ..).trans hy)
  have ha := le_add_of_nonneg_right (a := T) (Nat.cast_nonneg (α := ℝ) i)
  have hu := D.tiltlocal G hs hl (hz.trans ha) ((earlier T hi).trans ht') hx
    (hx'.trans (pow_le_pow_left₀ hh ha 2)) hI side (Short.plain u) le_rfl (by simp)
  have eq (z : Plans J L M B) :
      planLevel P s L M B (T+i) m φ₁ side z = Short.plain u ↔
      scalarPath P s L M B T m φ₁ side i z = u := by
    exact ⟨fun h ↦ congrFun h (),fun h ↦ funext fun ⟨⟩ ↦ h⟩
  simp only [eq, Fintype.card_unit,pow_one,he,D.normalized,dotProduct_zero,sub_zero,zero_sub] at hu
  rw [G.path_mass]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

end Blocks

end
end
end PolynomialVisits
