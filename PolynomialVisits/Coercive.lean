module

public import PolynomialVisits.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A global quadratic bound on the torus from a lattice right inverse -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
open Complex (I)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {b : ι → ℝ} {x y : κ → ℝ}
  {t : ι → ℝ≥0} {u B D : ℝ} {k : κ → ℤ}

def inverseSize (l : κ → ι → ℤ) := 1 + ∑ a, ∑ i, |(l a i:ℝ)|
def decayRate (l : κ → ι → ℤ) := 1 / (2 * (π * inverseSize l)^2)

omit [DecidableEq ι] [DecidableEq κ] in
theorem inverseSize_pos (l : κ → ι → ℤ) : 0 < inverseSize l := by
  unfold inverseSize
  positivity

omit [DecidableEq ι] [DecidableEq κ] in
theorem decayRate_pos (l : κ → ι → ℤ) : 0 < decayRate l := by
  have := inverseSize_pos l
  unfold decayRate
  positivity

omit [DecidableEq ι] [DecidableEq κ] in
theorem inverseSize_row (l : κ → ι → ℤ) (a : κ) :
    ∑ i, |(l a i:ℝ)| ≤ inverseSize l := by
  refine le_trans (single_le_sum (f := fun a ↦ ∑ i, |(l a i:ℝ)|)
    (fun a _ ↦ sum_nonneg fun i _ ↦ abs_nonneg _) (mem_univ a)) ?_
  exact le_add_of_nonneg_left zero_le_one

omit [DecidableEq ι] [DecidableEq κ] in
theorem weighted_root_bound (l : κ → ι → ℤ) (a : κ) (f : ι → ℝ) :
    ∑ i, |(l a i:ℝ)| * f i ≤ inverseSize l * √(∑ i, (f i)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (inverseSize_row l a) (sqrt_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact le_trans (le_abs_self _)
    ((sqrt_sq_eq_abs _).ge.trans (sqrt_le_sqrt (single_le_sum
      (f := fun i ↦ (f i)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))))

omit [DecidableEq ι] [DecidableEq κ] in
theorem decay_of_square {A : ℝ} (ha : 0 ≤ A) (he : ‖y‖ ≤ π * (inverseSize l * √A)) :
    decayRate l * ‖y‖^2 ≤ A / 2 := by
  have ht := inverseSize_pos l
  rw [← mul_assoc] at he
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,sq_sqrt ha] at hh
  rw [decayRate,one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem Lifts.torus (hl : Lifts φ l) (hy : ‖y‖ ≤ π) :
    decayRate l * ‖y‖^2 ≤ ∑ i, (1 - cos (angle φ y i)) := by
  let f (i : ι) := chord (angle φ y i)
  have he : ‖y‖ ≤ π * (inverseSize l * √(∑ i, f i^2)) := by
    have := inverseSize_pos l
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
    have ha := (norm_le_pi_norm y a).trans hy
    rw [Real.norm_eq_abs] at ha ⊢
    refine (abs_le_chord ha).trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
    rw [← hl.represent y a]
    exact (chord_sum _ _).trans ((sum_le_sum (fun i _ ↦ chord_int (l a i)
      (angle φ y i))).trans (weighted_root_bound l a f))
  have hd := decay_of_square (sum_nonneg fun _ _ ↦ sq_nonneg _) he
  simp only [f,chord_sq,← mul_sum] at hd
  linarith

theorem Lifts.euclidean (hl : Lifts φ l) (y : κ → ℝ) :
    decayRate l * ‖y‖^2 ≤ (∑ i, (angle φ y i)^2) / 2 := by
  refine decay_of_square (sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  have := inverseSize_pos l
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith [one_le_pi_div_two] : 1 ≤ π))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs,← hl.represent y a]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  simpa only [sq_abs] using weighted_root_bound l a (fun i ↦ |angle φ y i|)

end
end
end PolynomialVisits
