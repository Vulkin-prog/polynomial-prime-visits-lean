module

public import PolynomialVisits.ParityIndices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive count criterion with divergent harmonic subseries of both parities -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}
variable {J : Set ℕ} {a δ C : ℝ} {r : ℕ}

open Asymptotics ArithmeticFunction

def partialSign (n : ℕ) := ∑ m ∈ Ioc 0 n, quadraticSign m

theorem partial_bound (n : ℕ) : |partialSign n| ≤ n := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp [quadraticSign_norm,Nat.card_Ioc]

theorem partial_estimate (h : Tendsto bias atTop (𝓝 0)) (hd : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |partialSign n| ≤ B + δ*n := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h δ hd)
  let B := max 1 (2*x)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  refine ⟨B,hB,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : (n:ℝ) ≤ B
    · exact (partial_bound n).trans (hn.trans (le_add_of_nonneg_right (by positivity)))
    let z := (n:ℝ)/2
    let m := ⌊z⌋₊
    have hu : max 1 (2*x) < (n:ℝ) := lt_of_not_ge hn
    obtain ⟨hp,hq⟩ := max_lt_iff.mp hu
    have hm : m < n := (Nat.floor_lt (by unfold z; positivity)).mpr (by unfold z; linarith)
    have hh := hx z (by unfold z; linarith)
    rw [Real.dist_eq,sub_zero,bias,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (dyad z).card)] at hh
    have he : dyad z = Ioc m n := by
      unfold dyad
      rw [show 2*z = (n:ℝ) by unfold z; ring,Nat.floor_natCast]
    rw [he,Nat.card_Ioc,Nat.cast_sub hm.le] at hh
    have hw := (div_lt_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hm) : 0 < (n:ℝ)-m)).mp hh
    rw [partialSign,←sum_Ioc_consecutive quadraticSign (Nat.zero_le m) hm.le]
    have hi := ih m hm
    rw [partialSign] at hi
    refine (abs_add_le ..).trans ?_
    linarith

theorem little_o (h : Tendsto bias atTop (𝓝 0)) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) := by
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨B,hB,h⟩ := partial_estimate h (half_pos hε)
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (B/(ε/2))] with x hx h'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx]
  have hw := (div_le_iff₀ (half_pos hε)).mp h'
  exact (h ⌊x⌋₊).trans (by nlinarith [Nat.floor_le hx])

/-- Corollary 1.4 with both divergent subseries. The two upper limits in
`PositiveBound` take values in the extended reals, and are taken in the order
of the paper. Neither the upper limit hypothesis nor the cancellation it
would imply is asserted here without the other data of the implication. -/
theorem chowla_on (hJ : BothParities J) (h : PositiveBound J) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) :=
  little_o (dyadic_chowla hJ h)

/-- The unrestricted version of the positive count hypothesis. -/
theorem chowla (h : limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * positiveCount x j : ℝ) : EReal)) atTop) atTop ≤
      ((1 / (2 * √(2 * π)):ℝ):EReal)) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) := by
  apply chowla_on harmonic_univ
  unfold PositiveBound threshold
  rw [Filter.principal_univ,inf_top_eq]
  exact h

end
end
end PolynomialVisits.Signs
