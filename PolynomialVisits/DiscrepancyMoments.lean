module

public import PolynomialVisits.UniformDiscrepancy
public import PolynomialVisits.TailWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An untruncated exponential moment and arbitrary power moments of the discrepancy -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hb : 1 ≤ B)
include H hv hb

theorem Prescription.exponential_moment (hm : 1 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M) :
    Moment R.plan.law (fun z ↦ exp (distanceRate ι C σ B/2 * discrepancy P s z))
      (exponentialCost (distanceRate ι C σ B) (distanceFactor C σ B)) :=
  R.weight.moment_of_tail (fun _ ↦ distance_nonneg _ _)
    (distanceRate_bounds ι H.scale.positive H.scale.roots.pos hb).1
    ((by norm_num : (0:ℝ) ≤ 46).trans (factor_ge C σ B))
    (fun _ ht ↦ H.all_heights R hv hb hm hz ht)

/-- (Dmoment), with constants independent of both translations and prescriptions. -/
theorem Prescription.dmoment (hm : 1 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)
    {a : ℝ} (ha : 0 ≤ a) :
    Moment R.plan.law (fun z ↦ discrepancy P s z ^ a)
      (powerCost a (distanceRate ι C σ B/2) *
        exponentialCost (distanceRate ι C σ B) (distanceFactor C σ B)) := by
  have hc := (distanceRate_bounds ι H.scale.positive H.scale.roots.pos hb).1
  refine (H.exponential_moment R hv hb hm hz).dominate R.weight
    (fun z ↦ rpow_nonneg (distance_nonneg _ _) _) ?_ ?_
  · unfold powerCost
    positivity
  intro z
  exact power_le_exp (distance_nonneg _ _) ha (by positivity)

end
end
end PolynomialVisits.Valuations
