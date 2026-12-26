module

public import PolynomialVisits.EventBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Converting discrete exponential tails to moments on arbitrary index sets -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}

open Real
variable {F : α → ℝ} {a b c K : ℝ}

def Moment (μ : α → ℝ) (F : α → ℝ) (K : ℝ) :=
  Summable (fun x ↦ μ x * F x) ∧ (∑' x, μ x * F x) ≤ K

theorem finite_moment (hw : Weight μ) (hF : ∀ x, 0 ≤ F x)
    (h : ∀ s : Finset α, ∑ x ∈ s, μ x * F x ≤ K) : Moment μ F K := by
  have he : 0 ≤ (fun x ↦ μ x * F x) := fun x ↦ mul_nonneg (hw.pos x) (hF x)
  exact ⟨summable_of_sum_le he h,Real.tsum_le_of_sum_le he h⟩

theorem Weight.group (hw : Weight μ) (hF : ∀ x, 0 ≤ F x)
    {g : ℕ → ℝ} (f : α → ℕ)
    (hg : ∀ n, 0 ≤ g n) (hs : HasSum g K)
    (h : ∀ n, ∀ S : Finset α, (∀ x ∈ S, f x = n) → ∑ x ∈ S, μ x * F x ≤ g n) :
    Moment μ F K := by
  refine finite_moment hw hF fun S ↦ ?_
  rw [←sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun x hx ↦ mem_image_of_mem _ hx)]
  exact (sum_le_sum (fun n _ ↦ h n _ (fun x hx ↦ (mem_filter.mp hx).2))).trans
    ((hs.summable.sum_le_tsum _ (fun n _ ↦ hg n)).trans_eq hs.tsum_eq)

def exponentialCost (c K : ℝ) := K * exp (c/2) * (1-exp (-(c/2)))⁻¹

theorem Weight.moment_of_tail (hw : Weight μ) (hF : ∀ x, 0 ≤ F x)
    (hc : 0 < c) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 ≤ t → prob μ (fun x ↦ t ≤ F x) ≤ K*exp (-(c*t))) :
    Moment μ (fun x ↦ exp (c/2 * F x)) (exponentialCost c K) := by
  have he := (hasSum_geometric_of_lt_one (exp_pos (-(c/2))).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left (K * exp (c/2))
  refine hw.group (fun _ ↦ (exp_pos _).le) (fun x ↦ ⌊F x⌋₊)
    (fun n ↦ by positivity) he ?_
  intro n S hn
  let H (x) := (n:ℝ) ≤ F x
  have h₁ : ∑ x ∈ S, μ x ≤ K*exp (-(c*n)) := by
    refine le_trans ?_ (h n (Nat.cast_nonneg _))
    have hh := hw.event H
    refine le_trans (sum_le_sum ?_) ((hh.summable.sum_le_tsum S
      (fun x _ ↦ (hw.part H).pos x)).trans_eq hh.tsum_eq)
    intro x hx
    have hg : H x := by unfold H; rw [←hn x hx]; exact Nat.floor_le (hF x)
    simp [Matching.part,hg]
  calc
    _ ≤ ∑ x ∈ S, μ x * exp (c/2 * (n+1)) := by
      refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ (by positivity))) (hw.pos x)
      rw [←hn x hx]
      exact (Nat.lt_floor_add_one (F x)).le
    _ ≤ K*exp (-(c*n)) * exp (c/2 * (n+1)) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
    _ = _ := by
      rw [mul_assoc,←exp_add,←exp_natCast_mul,mul_assoc,←exp_add]
      congr 2
      ring

theorem Moment.dominate {G : α → ℝ} (hf : Moment μ F K) (hw : Weight μ)
    (hG : ∀ x, 0 ≤ G x) (hb : 0 < b) (h : ∀ x, G x ≤ b * F x) :
    Moment μ G (b*K) := by
  refine finite_moment hw hG fun S ↦ ?_
  calc
    _ ≤ ∑ x ∈ S, b * (μ x * F x) := sum_le_sum fun x _ ↦ by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h x) (hw.pos x)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hb.le
      exact (hf.1.sum_le_tsum S (fun x _ ↦ mul_nonneg (hw.pos x)
        (nonneg_of_mul_nonneg_right ((hG x).trans (h x)) hb))).trans hf.2

def powerCost (a c : ℝ) :=
  1 + ((⌈a⌉₊).factorial : ℝ) / c ^ (⌈a⌉₊)

theorem power_le_exp {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 < c) :
    x ^ a ≤ powerCost a c * exp (c*x) := by
  rcases le_total x 1 with h|h
  · have hh : 1 ≤ powerCost a c := le_add_of_nonneg_right (by positivity)
    exact (rpow_le_one hx h ha).trans (one_le_mul_of_one_le_of_one_le hh
      (one_le_exp_iff.mpr (mul_nonneg hc.le hx)))
  have he := pow_div_factorial_le_exp (c*x) (mul_nonneg hc.le hx) ⌈a⌉₊
  rw [div_le_iff₀ (by positivity),mul_pow] at he
  refine (rpow_le_rpow_of_exponent_le h (Nat.le_ceil a)).trans ?_
  rw [rpow_natCast,powerCost,add_mul,one_mul]
  refine le_add_of_nonneg_of_le (exp_pos _).le ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end
end
end PolynomialVisits.Matching
