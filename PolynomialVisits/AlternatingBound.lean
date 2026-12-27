module

public import PolynomialVisits.AlternatingAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform squared error for each initial segment of the alternating levels -/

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

variable {d : ℕ} {m C : ℝ}

def alternatingPrice (d : ℕ) (C : ℝ) :=
  2*(2*√(2*π*d))^2*|C| + 2*∑' j : ℕ, (1:ℝ)/(j:ℝ)^3

theorem alternatingPrice_nonneg (d : ℕ) (C : ℝ) : 0 ≤ alternatingPrice d C := by
  unfold alternatingPrice
  have hh : 0 ≤ ∑' j : ℕ, (1:ℝ)/(j:ℝ)^3 := tsum_nonneg fun _ ↦ by positivity
  positivity

theorem Both.alternating (h : Both E Z W f σ d S C) (hd : 1 ≤ d)
    (hW : ∀ a ∈ E, ‖W a‖ ≤ 1) (hf : ∀ a ∈ E, ‖f a‖ ≤ 1) (hn : Icc 1 n ⊆ S) :
    Alternating (observedSign E Z W σ d) (complexMean E W).re (complexMean E f).re
      (alternatingPrice d C) n := by
  let e (j) := (totalError E Z W f σ d j ^ 2 + maxError E Z W f σ d j ^ 2) / (j:ℝ)
  let c := 2*(2*√(2*π*d))^2
  have hc : 0 ≤ c := by unfold c;positivity
  have he : ∑ j ∈ Icc 1 n, e j ≤ |C| :=
    (sum_le_sum_of_subset_of_nonneg hn (fun j _ _ ↦ by unfold e;positivity)).trans
      (h.2.trans (le_abs_self _))
  have hs := (summable_one_div_nat_pow.mpr (by decide : 1 < 3)).sum_le_tsum (Icc 1 n)
    (fun _ _ ↦ by positivity)
  have hh := add_le_add (mul_le_mul_of_nonneg_left he hc)
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum,mul_sum,←sum_add_distrib] at hh
  refine le_trans (sum_le_sum (s := Icc 1 n) fun j hj ↦ ?_) hh
  have hp := (mem_Icc.mp hj).1
  have hu : 0 < (j:ℝ) := Nat.cast_pos.mpr hp
  have ha := sign_point hd hp hW hf (h.1 j (hn hj) false (index d j))
  refine (div_le_div_of_nonneg_right ha hu.le).trans ?_
  unfold e
  have hg := mul_nonneg hc (sq_nonneg (totalError E Z W f σ d j))
  change (c * _ + _) / _ ≤ c * _ + _
  field_simp
  nlinarith [mul_nonneg hg (sq_nonneg (j:ℝ))]

def levels (P : ℤ[X]) (x : ℝ) (W : ℕ → ℂ) :=
  observedSign (dyad x) (largeCount P x) W (smallSign P x) (factorCount P)

def densityMean (x : ℝ) (W : ℕ → ℂ) := (complexMean (dyad x) W).re

theorem alternating (hP : Regular P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
      ∀ n : ℕ, Icc 1 n ⊆ indices x →
      Alternating (levels P x W) (densityMean x W) (densityMean x (full P W)) C n := by
  obtain ⟨C,hC⟩ := small_sign hP
  refine ⟨_,alternatingPrice_nonneg (factorCount P) C,?_⟩
  filter_upwards [hC] with x hx
  intro W hW n hn
  exact (hx W hW).1.alternating (Nat.cast_pos.mp hP.positive) hW (full_bound P hW) hn

end Signs

end
end
end PolynomialVisits
