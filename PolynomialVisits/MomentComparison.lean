module

public import PolynomialVisits.CountTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative transfer of moments at any exponent below one half -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a b J A B D : ℝ} {p q d T : ℕ}

/-- Small values are handled by the Lipschitz bound, and large ones by the
higher moments of either variable. The auxiliary power p is free. -/
theorem power_compare (x y : ℝ) (q p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    r^p * |x^q - y^q| ≤ (q:ℝ) * r^(q+p) * |x-y| +
      2 * (|x|^(q+p) + |y|^(q+p)) := by
  let z := max |x| |y|
  have hz : 0 ≤ z := le_trans (abs_nonneg _) (le_max_left ..)
  have hp := zero_le_one.trans hr
  rcases le_total z r with h|h
  · have hh : z^(q-1) ≤ r^q :=
      (pow_le_pow_left₀ hz h (q-1)).trans (pow_le_pow_right₀ hr (Nat.sub_le ..))
    have hu := (abs_pow_sub_pow_le x y q).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left hu (pow_nonneg hp p)) ?_
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    rw [pow_add]
    ring
  · have hu : |x^q - y^q| ≤ 2*z^q := by
      refine (abs_sub ..).trans ?_
      rw [abs_pow,abs_pow,two_mul]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _)
    refine (mul_le_mul (pow_le_pow_left₀ hp h p) hu (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_left_comm,mul_comm (z^p),← pow_add]
    unfold z
    rw [max_pow_of_nonneg (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))) (by norm_num)

def saving (q p : ℕ) : ℝ := p / (2 * ((q:ℝ)+p))

theorem saving_pos (q : ℕ) (hp : 0 < p) : 0 < saving q p := by
  unfold saving
  positivity

theorem saving_limit (q : ℕ) : Tendsto (saving q) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun p : ℕ ↦ 1 / (2 * ((q:ℝ)/p + 1))) atTop (𝓝 (1/2)) := by
    have hu := (tendsto_const_nhds (x := (q:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [Pi.div_def,zero_add,mul_one] using (tendsto_const_nhds (x := (1:ℝ))).div
      ((hu.add_const 1).const_mul 2) (by norm_num)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  unfold saving
  field_simp

theorem price_compare (hJ : 1 ≤ J) (hp : 0 < p) (x y : ℝ) (q : ℕ) :
    J ^ saving q p * |x^q - y^q| ≤ (q:ℝ) * √J * |x-y| +
      2 * (|x|^(q+p) + |y|^(q+p)) := by
  have h := zero_lt_one.trans_le hJ
  let r := √J ^ ((↑(q+p:ℕ):ℝ)⁻¹)
  have hr : 1 ≤ r := Real.one_le_rpow (one_le_sqrt.mpr hJ) (by positivity)
  have he : r^(q+p) = √J := rpow_inv_natCast_pow (sqrt_nonneg _) (by omega)
  have ht : r^p = J ^ saving q p := by
    dsimp only [r]
    rw [sqrt_eq_rpow,← rpow_mul h.le,← rpow_mul_natCast h.le,Nat.cast_add]
    congr 1
    unfold saving
    field_simp
  rw [← ht,← he]
  exact power_compare x y q p hr

theorem compare_moments (hJ : 1 ≤ J) (hp : 0 < p) (q : ℕ)
    (hx : ∀ i : ℕ, Integrable (fun z ↦ X z ^ i) μ)
    (hy : ∀ i : ℕ, Integrable (fun z ↦ Y z ^ i) μ)
    (ha : (∫ z, |X z|^(q+p) ∂μ) ≤ A) (hb : (∫ z, |Y z|^(q+p) ∂μ) ≤ B)
    (hd : (∫ z, |X z - Y z| ∂μ) ≤ D / √J) :
    J ^ saving q p * |(∫ z, X z^q ∂μ) - (∫ z, Y z^q ∂μ)| ≤ q * D + 2 * (A+B) := by
  have h₁ : Integrable X μ := by simpa using hx 1
  have h₂ : Integrable Y μ := by simpa using hy 1
  have h₃ : Integrable (fun z ↦ |X z - Y z|) μ := (h₁.sub h₂).abs
  have h₄ : Integrable (fun z ↦ |X z|^(q+p)) μ := by
    simpa only [abs_pow] using (hx (q+p)).abs
  have h₅ : Integrable (fun z ↦ |Y z|^(q+p)) μ := by
    simpa only [abs_pow] using (hy (q+p)).abs
  have h₆ : Integrable (fun z ↦ |X z|^(q+p) + |Y z|^(q+p)) μ := h₄.add h₅
  have h₇ : Integrable (fun z ↦ |X z^q - Y z^q|) μ := ((hx q).sub (hy q)).abs
  have h := zero_lt_one.trans_le hJ
  rw [← integral_sub (hx q) (hy q)]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans ?_
  rw [← integral_const_mul]
  have hi := integral_mono (h₇.const_mul (J ^ saving q p))
    ((h₃.const_mul (q * √J)).add (h₆.const_mul 2))
    (fun z ↦ price_compare hJ hp (X z) (Y z) q)
  refine hi.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h₃.const_mul _) (h₆.const_mul _),integral_const_mul,
    integral_const_mul,integral_add h₄ h₅]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by field_simp)

end Occupation

end
end
end PolynomialVisits
