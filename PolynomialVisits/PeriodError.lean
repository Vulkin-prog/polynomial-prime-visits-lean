module

public import PolynomialVisits.PeriodAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Relative discrepancy on an interval with arbitrary deletions -/

namespace PolynomialVisits.Relative
open Finset Filter Real
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {q d e N : ℕ} {f g : ℕ → ℝ} {S : Finset ℕ}

def average {α : Type*} (S : Finset α) (f : α → ℝ) :=
  (∑ z ∈ S, f z) / S.card

theorem Period.point (h : Period q f) (z : ℕ) :
    f z ≤ q * density q f := by
  rw [← h.mass,h.eq z (z%q) (Nat.mod_mod _ _).symm]
  exact single_le_sum (fun a _ ↦ h.nonneg a) (mem_range.mpr (Nat.mod_lt _ h.pos))

theorem Period.full (h : Period q f) (m : ℕ) :
    ∑ a ∈ range (m*q), f a = (↑(m*q):ℝ) * density q f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_add,add_mul,← h.mass]
    refine congrArg (_ + ·) (sum_congr rfl fun a _ ↦ ?_)
    exact h.eq _ _ (by simp [Nat.ModEq])

theorem Period.range_error (h : Period q f) (N : ℕ) :
    |(∑ z ∈ range N, f z) - N * density q f| ≤ q * density q f := by
  let m := N/q
  have he : N = m*q + N%q := by rw [mul_comm];exact (Nat.div_add_mod _ _).symm
  have h₁ : (∑ z ∈ range (N%q), f (m*q+z)) = ∑ z ∈ range (N%q), f z :=
    sum_congr rfl fun a _ ↦ h.eq _ _ (by simp [Nat.ModEq])
  have h₂ : (∑ z ∈ range (N%q), f z) ≤ q * density q f := by
    rw [← h.mass]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt _ h.pos).le)
      (fun z _ _ ↦ h.nonneg z)
  have h₃ := sum_nonneg (s := range (N%q)) (f := f) fun a _ ↦ h.nonneg a
  have h₄ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.mod_lt N h.pos).le) h.density_nonneg
  have h₅ := mul_nonneg (Nat.cast_nonneg (N%q)) h.density_nonneg
  conv_lhs => rw [he,sum_range_add,h.full,h₁,Nat.cast_add]
  rw [abs_le]
  constructor <;> linarith

theorem Period.deleted_error (h : Period q f) (hS : S ⊆ range N) :
    |(∑ a ∈ S, f a) - S.card * density q f| ≤
      (((range N \ S).card:ℝ) + 1) * q * density q f := by
  let T := range N \ S
  have hc : (T.card:ℝ) = N - (S.card:ℝ) := by
    unfold T
    rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS),card_range]
  have hs : ∑ a ∈ T, f a ≤ T.card * (q * density q f) := by
    simpa using sum_le_sum (s := T) (fun z _ ↦ h.point z)
  have hl := sum_nonneg (s := T) (f := f) (fun z _ ↦ h.nonneg z)
  have hd : (T.card:ℝ) * density q f ≤ T.card * (q * density q f) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.density_nonneg
      (by exact_mod_cast h.pos)) (Nat.cast_nonneg _)
  have hh : (∑ a ∈ T, f a) + ∑ a ∈ S, f a = ∑ a ∈ range N, f a :=
    sum_sdiff hS
  have he := abs_le.mp (h.range_error N)
  change _ ≤ (T.card+1:ℝ) * q * density q f
  rw [abs_le]
  have hb := congrArg (· * density q f) hc
  change (T.card:ℝ) * _ = _ at hb
  constructor <;> linarith only [hb,hs,hh,hl,hd,he,
    mul_nonneg (Nat.cast_nonneg T.card) h.density_nonneg]

theorem Period.average_error (h : Period q f) (hS : S ⊆ range N)
    (hs : 0 < S.card) {δ : ℝ} (hd : (((range N \ S).card:ℝ) + 1) * q ≤ δ * S.card) :
    |average S f - density q f| ≤ δ * density q f := by
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr hs
  rw [average,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  convert le_trans (h.deleted_error hS)
    (mul_le_mul_of_nonneg_right hd h.density_nonneg) using 1
  ring

end
end
end PolynomialVisits.Relative
