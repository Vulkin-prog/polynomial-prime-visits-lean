module

public import PolynomialVisits.SelectedPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite Euler bound for selected divisors with a first-hit bonus -/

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

def divisorTerm (C A R : ℝ) (p n : ℕ) :=
  exp (premium A R n) * ((if n ≠ 0 then C else 1) / (p:ℝ)^n)

def eulerCost (C A R ρ : ℝ) := exp (A+R) * C * (1 / (1-ρ))

theorem eulerCost_nonneg (hc : 0 ≤ C) (hρ : ρ < 1) (A R : ℝ) :
    0 ≤ eulerCost C A R ρ :=
  mul_nonneg (mul_nonneg (exp_pos _).le hc) (one_div_nonneg.mpr (sub_nonneg.mpr hρ.le))

theorem divisorTerm_nonneg (hc : 0 ≤ C) (A R : ℝ) (p n : ℕ) :
    0 ≤ divisorTerm C A R p n := by
  unfold divisorTerm
  split <;> positivity

theorem divisor_succ (C A R : ℝ) (p n : ℕ) :
    divisorTerm C A R p (n+1) =
      exp (A+R) * C / p * (exp A / p)^n := by
  simp only [divisorTerm,premium,Nat.succ_ne_zero,ite_eq_left (Nat.succ_ne_zero n),
    ite_false,Nat.cast_succ]
  rw [show A * ((n:ℝ)+1) + R = (A+R) + n * A by ring,exp_add,exp_natCast_mul,
    pow_succ,div_pow]
  ring

theorem divisor_local (hc : 0 ≤ C) (hρ : ρ < 1) (hq : exp A / p ≤ ρ)
    (R : ℝ) (V : Finset ℕ) :
    ∑ n ∈ V, divisorTerm C A R p n ≤ exp (eulerCost C A R ρ / p) := by
  let k := V.sup id
  have he : V ⊆ range (k+1) := fun n hn ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  refine (sum_le_sum_of_subset_of_nonneg he (fun n _ _ ↦ divisorTerm_nonneg hc A R p n)).trans ?_
  rw [sum_range_succ']
  simp only [divisor_succ,←mul_sum,show divisorTerm C A R p 0 = 1 by
    simp [divisorTerm,premium]]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (partial_geometric (by positivity) hq hρ k)
    (by positivity : 0 ≤ exp (A+R) * C / p)) _) ?_
  rw [←mul_div_right_comm]
  exact add_one_le_exp _

include hp in
theorem divisor_product (C A R : ℝ) (e : T → ℕ) :
    exp (chargeList A R e) *
      (C^(composePowers e).primeFactors.card / (composePowers e:ℝ)) =
    ∏ p : T, divisorTerm C A R p.val (e p) := by
  rw [compose_support hp,card_image_of_injective _ Subtype.val_injective,
    chargeList,exp_sum,composePowers,Nat.cast_prod]
  simp only [divisorTerm,prod_mul_distrib,prod_div_distrib,Nat.cast_pow,
    ←prod_filter,prod_const]

include hp in
theorem divisor_euler (hc : 0 ≤ C) (hρ : ρ < 1) (hq : ∀ p ∈ T, exp A / p ≤ ρ)
    (R : ℝ) (V : Finset (T → ℕ)) :
    ∑ e ∈ V, exp (chargeList A R e) *
      (C^(composePowers e).primeFactors.card / (composePowers e:ℝ)) ≤
    exp (eulerCost C A R ρ * ∑ p ∈ T, (p:ℝ)⁻¹) := by
  simp_rw [divisor_product hp]
  refine (finite_mass_le (u := fun p : T ↦ divisorTerm C A R p.val)
    (fun p ↦ divisorTerm_nonneg hc A R p.val) V).trans ?_
  let : DecidableEq ℕ := fun a b ↦ Classical.propDecidable (a = b)
  refine (prod_le_prod₀ (s := (univ : Finset T))
    (f := fun p ↦ ∑ n ∈ V.image (fun z ↦ z p), divisorTerm C A R p.val n)
    (g := fun p ↦ exp (eulerCost C A R ρ / p.val))
    (fun p _ ↦ sum_nonneg fun n _ ↦ divisorTerm_nonneg hc A R p.val n)
    (fun p _ ↦ divisor_local hc hρ (hq _ p.2) R _)).trans_eq ?_
  rw [←exp_sum,←sum_attach T (fun p ↦ (p:ℝ)⁻¹),mul_sum]
  exact congrArg exp (sum_congr rfl fun _ _ ↦ div_eq_mul_inv ..)

end Valuations

end
end
end PolynomialVisits
