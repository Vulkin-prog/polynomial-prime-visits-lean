module

public import PolynomialVisits.OpeningQuadratics
public import PolynomialVisits.PositiveSubseries
public import PolynomialVisits.ParityBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exceptional thresholds and the two sides of the parity window -/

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

theorem exceptional_weight {w h : ℕ → ℝ} {e : ℝ} (he : 0 < e)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hh : ∑ j ∈ S, w j * |h j|^2 ≤ Q) :
    ∑ j ∈ S.filter (fun j : ℕ ↦ e ≤ |h j|), w j ≤ Q/e^2 := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine (sum_le_sum ?_).trans (le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j hj _ ↦ mul_nonneg (hw j hj) (sq_nonneg _))) hh)
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hh 2) (hw j hj)

theorem opening_exceptions : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop, ∀ e : ℝ, 0 < e →
    (∑ j ∈ (indices x).filter (fun j : ℕ ↦ e ≤ |√(j:ℝ) * equalCounts x j - 1/(2*√π)|),
      1/√(j:ℝ)) ≤ Q/e^2 ∧
    (∑ j ∈ (indices x).filter (fun j : ℕ ↦ e ≤ |(j:ℝ) * equalCenters x j - 1/(2*π)|),
      1/(j:ℝ)) ≤ R/e^2 := by
  obtain ⟨Q,R,h⟩ := opening
  refine ⟨Q,R,?_⟩
  filter_upwards [h] with x hx
  intro e he
  exact ⟨exceptional_weight he (fun _ _ ↦ by positivity) hx.1,
    exceptional_weight he (fun _ _ ↦ by positivity) hx.2⟩

theorem Carries.outside (h : Carries E Z W f σ S) (hj : j ∈ S) (hj' : 0 < j) (hb : 0 ≤ b)
    (hf : ∀ n ∈ E, ‖f n‖ ≤ 1) {T θ : ℝ} (ht : 0 ≤ T) (ha : Away (T/√j) θ) :
    ‖signedMean E Z W σ j (phase θ)‖ ≤
      totalError E Z W f σ b j + exp (-(b*T^2)/(2*π^2)) := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h.frequency hj b θ) ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mean_le hf)).trans ?_
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr hj'
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ T/√j) ha.multiplier 2
  rw [mul_pow,multiplier_sq,div_pow,sq_sqrt hp.le] at he
  rw [Complex.norm_exp,exp_le_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
    Complex.add_re,Complex.one_re,wave_real,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp he) hb]

def exceptionalBand (P : ℤ[X]) (x : ℝ) (W : ℕ → ℂ) (η e : ℝ) :=
  (indices x).filter fun j ↦ ∃ θ, Away η θ ∧
    e ≤ ‖signedMean (dyad x) (largeCount P x) W (smallSign P x) j (phase θ)‖

theorem band_count (hP : Regular P) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) → ∀ η e : ℝ, 0 < η → 0 < e →
      ((exceptionalBand P x W η e).card:ℝ) ≤ C/(e*η)^2 := by
  obtain ⟨C,h⟩ := parity_band hP
  refine ⟨C,?_⟩
  filter_upwards [h] with x hx
  intro W hW η e hη he
  let v (j : ℕ) (θ : ℝ) := if Away η θ then
    ‖signedMean (dyad x) (largeCount P x) W (smallSign P x) j (phase θ)‖^2 else 0
  have hb (j) : BddAbove (Set.range (v j)) := by
    refine ⟨1,Set.forall_mem_range.mpr fun θ ↦ ?_⟩
    unfold v
    split
    · refine pow_le_one₀ (norm_nonneg _) (mean_le fun a ha ↦ ?_)
      simpa only [norm_mul,sign_norm,phase,wave_norm,mul_one] using hW a ha
    exact zero_le_one
  rw [mul_pow,mul_comm (e^2),←div_div,le_div_iff₀ (by positivity),←nsmul_eq_mul,
    ←sum_const]
  refine le_trans ?_ (hx W hW η hη)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show exceptionalBand P x W η e ⊆ indices x from filter_subset _ _) ?_)
  · refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨θ,ha,hh⟩ := (mem_filter.mp hj).2
    exact (pow_le_pow_left₀ he.le hh 2).trans (le_trans
      (le_of_eq (show _ = v j θ by simp [v,ha])) (le_ciSup (hb j) θ))
  intro j _ _
  exact (show 0 ≤ v j 0 by unfold v;split <;> positivity).trans (le_ciSup (hb j) 0)

end Signs

end
end
end PolynomialVisits
