module

public import PolynomialVisits.TiltedFibers
public import PolynomialVisits.SteinCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for a translation by one column of the lattice map -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

variable [DecidableEq ι]

theorem backward_norm {i : ι} (hi : 0 < (t i:ℝ)) (x : ι → ℤ) :
    ‖delta i (qC t) x‖ = qMass t x * (|(x i:ℝ) - t i| / t i) := by
  by_cases hx : ∀ a, 0 ≤ x a
  · have hh : delta i (qC t) x = ↑(qMass t x * (((x i:ℝ)-t i) / t i)) := by
      change (↑(qMass t (x-stepAt i)) : ℂ) - ↑(qMass t x) = _
      rw [neighbor_ratio hi hx,sub_div,div_self hi.ne',mul_sub,mul_one,Complex.ofReal_sub]
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hi,
      abs_of_nonneg (qMass_nonneg _ _)]
  · have hx' : ¬ (∀ a, 0 ≤ (x-Pi.single i 1 : ι → ℤ) a) := by
      intro h
      apply hx
      intro a
      have := h a
      by_cases ha : a = i
      · subst a
        simp only [Pi.sub_apply,Pi.single_eq_same] at this
        omega
      simpa [ha] using this
    have hz : qMass t x = 0 := ite_eq_right hx
    have hz' : qMass t (x-Pi.single i 1) = 0 := ite_eq_right hx'
    rw [delta,qC,qC,hz,hz',sub_self,norm_zero,zero_mul]

theorem exponent_single (t : ι → ℝ≥0) (i : ι) (s : ℝ) (x : ι → ℤ) :
    exponentAt t (Pi.single i s) x = s * ((x i:ℝ)-t i) := by
  rw [exponentAt,sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro _ _ hi
    rw [Pi.single_eq_of_ne hi,zero_mul]
  · simp

theorem scaled_score (hh : 0 < H) (hj : 0 < j) {s : ℝ} (hs : H*j ≤ s) (x : ℝ) :
    √j * (|x-s|/s) ≤ H⁻¹ * (exp (1/√j*(x-s)) + exp (-(1/√j)*(x-s))) := by
  have he (z : ℝ) : |z| ≤ exp z + exp (-z) := by
    apply abs_le.mpr
    constructor <;> linarith [add_one_le_exp z,add_one_le_exp (-z),exp_pos z,exp_pos (-z)]
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hz := he (1 / √j * (x-s))
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1 / √j),← neg_mul] at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ H⁻¹))
  field_simp
  rw [sq_sqrt hj.le]
  linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (x-s))]

omit [Fintype ι] in
theorem exponent_small {v : ℝ} (hj : 0 < j) (i : ι) (hv : |v| ≤ 1 / √j)
    (a : ι) : |(Pi.single i v : ι → ℝ) a| ≤ 1/√j := by
  by_cases he : a = i
  · simpa [he] using hv
  simp only [Pi.single_eq_of_ne he,abs_zero]
  positivity

def tiltAtom (t : ι → ℝ≥0) (v : ι → ℝ) (x : ι → ℤ) :=
  qMass t x * exp (exponentAt t v x)

theorem two_tilts (hh : 0 < H) (hj : 0 < j) {i : ι} (hi : H*j ≤ (t i:ℝ)) (x : ι → ℤ) :
    √j * ‖delta i (qC t) x‖ ≤ H⁻¹ * (tiltAtom t (Pi.single i (1/√j)) x +
      tiltAtom t (Pi.single i (-(1/√j))) x) := by
  have hp : 0 < (t i:ℝ) := lt_of_lt_of_le (by positivity) hi
  rw [backward_norm hp, tiltAtom, tiltAtom, exponent_single,exponent_single,← mul_add,
    mul_left_comm,mul_left_comm H⁻¹]
  exact mul_le_mul_of_nonneg_left (scaled_score hh hj hi _) (qMass_nonneg _ _)

def gradientMax (d n : ℕ) (H B : ℝ) := H⁻¹ * (2 * tiltedMax d n H B)

theorem Lifts.projected_score (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (i : ι) (k : κ → ℤ) :
    √j ^ Fintype.card κ * (√j * ‖pushMass φ (delta i (qC t)) k‖) ≤
      gradientMax (Fintype.card ι) (liftSize l) H B := by
  have hj' : 0 < j := by linarith
  let d := delta i (qC t)
  let f := tiltAtom t (Pi.single i (1/√j))
  let g := tiltAtom t (Pi.single i (-(1/√j)))
  have hp := hl.tilted_max hh hj ht hu
    (exponent_small hj' i (v := 1/√j) (abs_of_pos (by positivity)).le) k
  have hn := hl.tilted_max hh hj ht hu
    (exponent_small hj' i (v := -(1/√j)) (by rw [abs_neg,abs_of_pos (by positivity)])) k
  have hs : Summable d := delta_summable (qC_sum _) _
  have hf : Summable f := hp.1
  have hg : Summable g := hn.1
  have he : √j * ‖pushMass φ d k‖ ≤ H⁻¹ * (pushMass φ f k + pushMass φ g k) := by
    refine (mul_le_mul_of_nonneg_left (pushMass_norm φ hs k) (sqrt_nonneg _)).trans ?_
    rw [← pushMass_add φ hf hg]
    unfold pushMass
    rw [← tsum_mul_left,← tsum_mul_left]
    exact ((hs.norm.mul_left (√j)).subtype (· ∈ φ ⁻¹' {k})).tsum_le_tsum
      (fun x ↦ two_tilts hh hj' (ht i) x) (((hf.add hg).mul_left H⁻¹).subtype _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ √j ^ Fintype.card κ)).trans ?_
  rw [mul_left_comm,mul_add,gradientMax,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hp.2 hn.2) (by positivity)

theorem Lifts.column_lipschitz (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    (i : ι) (k : κ → ℤ) :
    √j ^ Fintype.card κ * √j *
      |pushMass φ (qMass t) (k - φ (stepAt i)) - pushMass φ (qMass t) k| ≤
      gradientMax (Fintype.card ι) (liftSize l) H B := by
  have he := hl.projected_score hh hj ht hu i k
  rw [pushMass_delta (qC_sum t),pushMass_qC,pushMass_qC,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_assoc] at he
  exact he

end
end
end PolynomialVisits
