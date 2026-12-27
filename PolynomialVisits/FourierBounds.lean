module

public import PolynomialVisits.FourierTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed Fourier moments and a summable local approximation -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {μ : Measure ℝ} {q n : ℕ} {u t v B : ℝ}

def power (μ : Measure ℝ) (q : ℕ) := ∫ x, x^q ∂μ
def absPower (μ : Measure ℝ) (q : ℕ) := ∫ x, |x|^q ∂μ
def FinitePowers (μ : Measure ℝ) := ∀ n : ℕ, Integrable (fun x ↦ x^n) μ
def Positive (μ : Measure ℝ) := ∀ᵐ x ∂μ, 0 ≤ x

theorem Positive.absPower_eq (h : Positive μ) (q : ℕ) : absPower μ q = power μ q := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [abs_of_nonneg hx]

theorem FinitePowers.abs (h : FinitePowers μ) (q : ℕ) : Integrable (fun x ↦ |x|^q) μ := by
  simpa only [abs_pow] using (h q).abs

theorem FinitePowers.mode (h : FinitePowers μ) (t : ℝ) (q : ℕ) :
    Integrable (Occupation.mode t q) μ :=
  (h.abs q).mono' (by unfold Occupation.mode phase; fun_prop)
    (Eventually.of_forall fun x ↦ (mode_norm ..).le)

theorem jet_zero (μ : Measure ℝ) (q : ℕ) : jet μ 0 q = (power μ q:ℂ) := by
  rw [jet,power,← integral_complex_ofReal]
  simp [mode,phase]

def polyJet (μ : Measure ℝ) (t u : ℝ) (q n : ℕ) :=
  ∑ m ∈ range n, coeff u m * jet μ t (q+m)

theorem jet_error (h : FinitePowers μ) (t u : ℝ) (q n : ℕ) :
    ‖jet μ (t+u) q - polyJet μ t u q n‖ ≤
      (2 * (4 * |u|)^n / (n.factorial:ℝ)) * absPower μ (q+n) := by
  have hi (m) (_ : m ∈ range n) :
      Integrable (fun x ↦ coeff u m * mode t (q+m) x) μ :=
    (h.mode _ _).const_mul _
  have hs := integrable_finsetSum _ hi
  rw [polyJet,jet]
  simp_rw [jet,← integral_const_mul]
  rw [← integral_finsetSum _ hi,← integral_sub (h.mode _ _) hs,absPower,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    ((h.mode _ _).sub hs).norm ((h.abs (q+n)).const_mul _) fun x ↦ mode_approx t u x q n)

def cap (B : ℝ) (q : ℕ) := 2 * q.factorial * B^q

theorem jet_estimate (h : FinitePowers μ) (hb : 0 ≤ B)
    (hu : 8 * B * |u| ≤ 1/2) (t : ℝ)
    (hc : absPower μ (q+n) ≤ cap B (q+n)) :
    ‖jet μ (t+u) q - polyJet μ t u q n‖ ≤
      (4 * q.factorial * (2*B)^q) * (1/2:ℝ)^n := by
  have hp : (0:ℝ) < n.factorial := by positivity
  refine (jet_error h t u q n).trans ?_
  unfold cap at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (joint_factorial q n) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity))
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hu n) (by positivity))
  field_simp
  simp only [pow_add,mul_pow,show (8:ℝ) = 4*2 from by norm_num]
  ring

end Occupation

end
end
end PolynomialVisits
