module

public import PolynomialVisits.HighDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential discrepancy tail at all heights -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}

def distanceRate (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  min (σ/2000) (1/8) / (6 * distanceLimit ι C B)

def distanceFactor (C σ B : ℝ) :=
  46 + (loss (min (σ/2000) (1/8))
    (max (sieveThreshold C (σ/2000)) ((64*C*(8*B+12))^2)))⁻¹

theorem gain_param (hl : 0 < L) (hℓ : 0 < log L) (hm : 1 ≤ M)
    (hz : 3/2 ≤ cutAt (exp L) M) :
    exp M ≤ 6 * (sieveParam L M * log (2 + sieveParam L M)) := by
  have he := exp_le_exp.mp (condition_loss hl hℓ (zero_le_one.trans hm) zero_le_one)
  have h₀ : log (3/2) ≤ L/exp M :=
    (log_le_log (by norm_num) hz).trans_eq (log_cut L M)
  have h₁ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/2 by norm_num)
  norm_num at h₁
  have ha := (le_div_iff₀ (exp_pos _)).mp (h₁.trans h₀)
  have hh : exp M / 3 ≤ min (M*exp M) L :=
    le_min (by linarith [le_mul_of_one_le_left (exp_pos M).le hm,exp_pos M]) (by linarith)
  linarith

theorem distanceRate_bounds (ι : Type*) [Fintype ι] (hs : 0 < σ) (hc : 0 ≤ C) (hb : 1 ≤ B) :
    0 < distanceRate ι C σ B ∧ distanceRate ι C σ B ≤ 1/(8*((Fintype.card ι:ℝ)+1)) := by
  have hp := one_le_price ι hb
  obtain ⟨hl,hr⟩ := limit_ge ι hc hb
  have hd := zero_lt_one.trans_le (hp.trans hl)
  have ha : 0 < min (σ/2000) (1/8) := lt_min (by positivity) (by norm_num)
  refine ⟨div_pos ha (by positivity),?_⟩
  rw [distanceRate,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : min (σ/2000) (1/8) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  exact (mul_le_of_le_one_left (by positivity) he).trans (by linarith)

theorem moderate_rate (ι : Type*) [Fintype ι] (hs : 0 < σ) (hc : 0 ≤ C) (hb : 1 ≤ B)
    (hl : 0 < L) (hℓ : 0 < log L) (hm : 1 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : 0 ≤ t) (hx : t ≤ distanceLimit ι C B * exp M) :
    loss (min (σ/2000) (1/8)) (min (t / price ι B) (sieveParam L M)) ≤
      exp (-(distanceRate ι C σ B * t)) := by
  let c := min (σ/2000) (1/8)
  have ha : 0 < c := lt_min (by positivity) (by norm_num)
  have hp := zero_lt_one.trans_le (one_le_price ι hb)
  have hk := (limit_ge ι hc hb).1
  have hd := hp.trans_le hk
  let u := min (t / price ι B) (sieveParam L M)
  have he : t ≤ 6 * distanceLimit ι C B * (u * log (2+u)) := by
    unfold u
    rcases le_total (t / price ι B) (sieveParam L M) with h|h
    · rw [min_eq_left h]
      have h₂ : (1:ℝ)/2 ≤ log 2 := by
        have h₀ := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
        norm_num at h₀
        exact h₀
      have hh := h₂.trans (log_le_log (by norm_num : (0:ℝ) < 2)
        (le_add_of_nonneg_right (show 0 ≤ t/price ι B by positivity)))
      have hv : price ι B ≤ 6 * distanceLimit ι C B * log (2+t/price ι B) :=
        by nlinarith
      have hw := mul_le_mul_of_nonneg_right hv (show 0 ≤ t/price ι B by positivity)
      rw [mul_div_cancel₀ _ hp.ne'] at hw
      linarith
    rw [min_eq_right h]
    exact hx.trans (by linarith [mul_le_mul_of_nonneg_left (gain_param hl hℓ hm hz) hd.le])
  apply exp_le_exp.mpr
  rw [neg_le_neg_iff,distanceRate,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by
    change c * t ≤ c * u * log (2+u) * (6 * distanceLimit ι C B)
    linarith [mul_le_mul_of_nonneg_left he ha.le])

theorem factor_ge (C σ B : ℝ) : 46 ≤ distanceFactor C σ B :=
  le_add_of_nonneg_right (inv_nonneg.mpr (exp_pos _).le)

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hb : 1 ≤ B)
include H hv hb

/-- The super-exponential rate up to M² is complemented by an exponential
bound with no upper restriction on the height. -/
theorem Prescription.all_heights (hm : 1 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M) (ht : 0 ≤ t) :
    prob R.plan.law (fun z ↦ t ≤ discrepancy P s z) ≤
      distanceFactor C σ B * exp (-(distanceRate ι C σ B * t)) := by
  have hc := H.scale.roots.pos
  have hσ := H.scale.positive
  have hl := H.regime.length
  have hℓ := zero_lt_one.trans_le H.scale.log_length
  have hg := factor_ge C σ B
  by_cases hh : distanceLimit ι C B * exp M ≤ t
  · have he := R.high H.scale.roots hv hl hb (zero_le_one.trans hm) hh
    refine he.trans (le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (show 1 ≤ distanceFactor C σ B
      by linarith)))
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff,div_eq_inv_mul,←one_div]
    exact mul_le_mul_of_nonneg_right (distanceRate_bounds ι hσ hc hb).2 ht
  let c := min (σ/2000) (1/8)
  let u := min (t / price ι B) (sieveParam L M)
  let U := max (sieveThreshold C (σ/2000)) ((64*C*(8*B+12))^2)
  have hc' : 0 < c := lt_min (by positivity) (by norm_num)
  have hp := zero_lt_one.trans_le (one_le_price ι hb)
  have hu : 0 ≤ u := le_min (by positivity) H.regime.pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moderate_rate ι hσ hc hb hl hℓ hm hz ht
    (le_of_not_ge hh)) (show 0 ≤ distanceFactor C σ B by linarith))
  change _ ≤ distanceFactor C σ B * loss c u
  rcases le_total U u with h|h
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    have hu' : price ι B * u ≤ t :=
      (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp (min_le_left _ _))
    exact (R.weight.mono (fun _ hz' ↦ hu'.trans hz')).trans
      ((H.scale_mismatch R hv hb h₁ (min_le_right _ _) h₂).trans
        (mul_le_mul_of_nonneg_right hg (exp_pos _).le))
  refine (R.weight.bound _).trans (R.law_sum.tsum_eq.trans_le ?_)
  have ha := loss_anti hc'.le hu h
  have hp' : 0 < loss c U := exp_pos _
  refine (inv_mul_cancel₀ hp'.ne').symm.trans_le ?_
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 46)) ha hp'.le
    (by linarith : 0 ≤ distanceFactor C σ B)

end
end
end PolynomialVisits.Valuations
