module

public import PolynomialVisits.DivisorEuler
public import PolynomialVisits.LinearBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential moments under conditioning, by a weighted divisor of controlled size -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

include hp in
theorem Prescription.selected_mean (H : Prescription P s S v N C σ L K u₀)
    (hv : BoundedValues P s (conditioned P s N S v) L B)
    (hs : Disjoint S T) (hr : 1 ≤ r) (hb : 4 * Fintype.card ι * B ≤ σ * r)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hρ : ρ < 1) (hq : ∀ p ∈ T, exp A / p ≤ ρ) :
    average (conditioned P s N S v)
      (fun z ↦ exp (chargeList A R (maxima (listing P s T z)) / r)) ≤
      exp (A+R) * (3 * exp (eulerCost C A R ρ * ∑ p ∈ T, (p:ℝ)⁻¹)) := by
  let E := conditioned P s N S v
  have hc := H.scale.roots.pos
  have hj (z : ℕ) (hz : z ∈ E) := hv.choose_divisor hp hz H.regime.length H.scale.positive
    hr hb hA hR
  choose! f hf hg hw using hj
  let V := E.image f
  let g (e : T → ℕ) (z : ℕ) := flag (composePowers e ∣ cost T (order P s z))
  have hi (e) (he : e ∈ V) :
      average E (g e) ≤ 3 * (C^(composePowers e).primeFactors.card / (composePowers e:ℝ)) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact H.divisor hp hs (compose_pos hp _).ne' (compose_subset hp _) (hg z hz)
  have he (z : ℕ) (hz : z ∈ E) :
      exp (chargeList A R (maxima (listing P s T z)) / r) ≤
        exp (A+R) * ∑ e ∈ V, exp (chargeList A R e) * g e z := by
    refine le_trans (exp_le_exp.mpr (hw z hz)) ?_
    rw [add_comm,exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    refine le_trans ?_ (single_le_sum (s := V) (f := fun e ↦ exp (chargeList A R e) * g e z)
      (fun _ _ ↦ mul_nonneg (exp_pos _).le (flag_bounds _).1) (mem_image_of_mem f hz))
    simp [g,flag,hf z hz]
  have hw' : ∑ e ∈ V, exp (chargeList A R e) * average E (g e) ≤
      3 * exp (eulerCost C A R ρ * ∑ p ∈ T, (p:ℝ)⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_euler hp hc hρ hq R V)
      (by norm_num : (0:ℝ) ≤ 3))
    rw [mul_sum]
    exact sum_le_sum fun e he ↦ (mul_le_mul_of_nonneg_left (hi e he)
      (exp_pos _).le).trans_eq (mul_left_comm ..)
  refine (div_le_div_of_nonneg_right (sum_le_sum he) (Nat.cast_nonneg E.card)).trans ?_
  rw [←mul_sum,mul_div_assoc,sum_comm,sum_div]
  simp only [←mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw' (exp_pos _).le

end Valuations

end
end
end PolynomialVisits
