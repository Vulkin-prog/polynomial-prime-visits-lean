module

public import PolynomialVisits.BalanceProduct
public import PolynomialVisits.SmallSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Room left by a rough divisor in the dyadic interval -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}

def rough (x : ℝ) (j d : ℕ) :=
  ∀ p ∈ d.primeFactors, cutAt x j < (p:ℝ)

def early (x : ℝ) (j : ℕ) := ⌊cutAt x j⌋₊.primesLE

theorem mem_early (hx : 0 < x) : p ∈ early x j ↔ p.Prime ∧ (p:ℝ) ≤ cutAt x j := by
  rw [early,Nat.mem_primesLE,Nat.le_floor_iff (by unfold cutAt; positivity : 0 ≤ cutAt x j),
    and_comm]

theorem rough_disjoint (hx : 0 < x) (hd : d ≠ 0) (h : rough x j d)
    (hp : p ∈ early x j) : d.Coprime p := by
  obtain ⟨hp,he⟩ := (mem_early hx).mp hp
  exact (hp.coprime_iff_not_dvd.mpr fun h₁ ↦ (not_lt.mpr he)
    (h p (Nat.mem_primeFactors.mpr ⟨hp,h₁,hd⟩))).symm

theorem early_bound (hx : 0 < x) (hp : p ∈ early x j) : log p ≤ log x / exp j := by
  obtain ⟨hp,he⟩ := (mem_early hx).mp hp
  refine (log_le_log (Nat.cast_pos.mpr hp.pos) he).trans_eq ?_
  simpa only [exp_log hx] using log_cut (log x) j

theorem cut_grows (j : ℕ) : Tendsto (fun x ↦ cutAt x j) atTop atTop :=
  tendsto_rpow_atTop (exp_pos _)

theorem sample_eq (hn : ∀ n ∈ dyad x, P.eval (n:ℤ) ≠ 0) :
    sample (singlePoly P) (shiftsAt x) (dyad x).card = range (dyad x).card := by
  exact filter_true_of_mem fun n h i ↦ by
    rw [eval_origin]
    exact hn _ (in_interval h)

theorem long_room (hη : 0 < η) : ∀ᶠ x : ℝ in atTop,
    ∀ d : ℕ, (d:ℝ) ≤ x^(1-η) → exp (9*η*log x/10) * d ≤ ((dyad x).card:ℝ) := by
  have he := tendsto_exp_atTop.comp ((tendsto_log_atTop.const_mul_atTop hη).atTop_div_const
    (by norm_num : (0:ℝ) < 10))
  filter_upwards [eventually_ge_atTop (2:ℝ),he.eventually (eventually_ge_atTop 2)]
    with x hx hx'
  intro d hd
  have hp : 0 < x := by linarith
  have hw : x-1 ≤ ((dyad x).card:ℝ) := by
    have hh : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.floor_mono (by linarith)
    rw [dyad,Nat.card_Ioc,Nat.cast_sub hh]
    linarith [Nat.floor_le hp.le,Nat.lt_floor_add_one (2*x)]
  change 2 ≤ exp (η*log x/10) at hx'
  have ht := mul_le_mul hx' hd (Nat.cast_nonneg _) (exp_pos _).le
  have hi := mul_le_mul_of_nonneg_left ht (exp_pos (9*η*log x/10)).le
  rw [Real.rpow_def_of_pos hp,←exp_add,←exp_add,
    show 9*η*log x/10+(η*log x/10+log x*(1-η)) = log x by ring,exp_log hp] at hi
  linarith

theorem ratio_room (j : ℕ) : ∀ᶠ x : ℝ in atTop, exp j ≤ log x / log (log x) := by
  have hh := isLittleO_log_id_atTop.bound (one_div_pos.mpr (exp_pos (j:ℝ)))
  filter_upwards [tendsto_log_atTop.eventually hh,
    tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with x hx hx'
  have hl := log_pos hx'
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (zero_lt_one.trans hx')] at hx
  rw [one_div,inv_mul_eq_div] at hx
  rw [le_div_iff₀ hl,mul_comm]
  exact (le_div_iff₀ (exp_pos _)).mp hx

theorem balance_small (hP : Regular P) (j : ℕ) (H : RootLimit (singlePoly P) C)
    (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, ∀ g, SignedTest g →
      |balance (singlePoly P) (shiftsAt x) (early x j) g| ≤ δ := by
  obtain ⟨D,hD⟩ := polynomial_mertens hP.2
  have he := (tendsto_log_atTop.comp (tendsto_log_atTop.comp (cut_grows j))).const_mul_atTop
    hP.positive
  filter_upwards [eventually_gt_atTop (0:ℝ),(cut_grows j).eventually (eventually_ge_atTop (3/2)),
    he.eventually (eventually_ge_atTop (D+((2*C+2*C^2)*squareSeries-log δ)/2))]
    with x hx h hh
  intro g hg
  have hp : ∀ p ∈ early x j, p.Prime := fun p hp ↦ ((mem_early hx).mp hp).1
  refine (H.balance_bound hp hg _).trans ?_
  rw [←Real.le_log_iff_exp_le hδ]
  change D+((2*C+2*C^2)*squareSeries-log δ)/2 ≤ factorCount P * log (log (cutAt x j)) at hh
  simp only [singlePoly,early]
  linarith [(abs_le.mp (hD _ h)).1]

end Signs

end
end
end PolynomialVisits
