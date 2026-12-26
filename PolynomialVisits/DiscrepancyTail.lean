module

public import PolynomialVisits.DiscrepancyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A distance tail uniform in the translations and the prescribed configuration -/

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

theorem loss_anti (hc : 0 ≤ c) (hx : 0 ≤ x) (ht : x ≤ t) :
    loss c t ≤ loss c x := by
  have hw := log_nonneg (show 1 ≤ 2+x by linarith)
  have he := log_le_log (show 0 < 2+x by linarith) (by linarith : 2+x ≤ 2+t)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul (mul_le_mul_of_nonneg_left ht hc)
    he hw (mul_nonneg hc (hx.trans ht))))

theorem loss_change (hc : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p) (ht : p^2 ≤ t) :
    loss c (t/p) ≤ loss (c/(2*p)) t := by
  have hp₀ := zero_lt_one.trans_le hp
  have ht₀ := (sq_pos_of_pos hp₀).trans_le ht
  have hx : p ≤ t/p := (le_div_iff₀ hp₀).mpr (by rwa [←sq])
  have he : log (2+t) ≤ 2*log (2+t/p) := by
    rw [show 2*log (2+t/p) = log ((2+t/p)^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ t/p by positivity),
      div_mul_cancel₀ t hp₀.ne']
  refine exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ c/(2*p)*t by positivity)).trans_eq ?_))
  field_simp

def tailRate (ι : Type*) [Fintype ι] (σ B : ℝ) :=
  min (σ/2000) (1/8) / (2 * price ι B)

def tailStart (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  max (price ι B ^ 2)
    (max (sieveThreshold C (σ/2000)) ((64*C*(8*B+12))^2) * price ι B)

def tailFactor (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  46 + (loss (tailRate ι σ B) (tailStart ι C σ B))⁻¹

theorem tailRate_pos (ι : Type*) [Fintype ι] (hs : 0 < σ) (hb : 1 ≤ B) :
    0 < tailRate ι σ B :=
  div_pos (lt_min (by positivity) (by norm_num)) (mul_pos (by norm_num)
    (zero_lt_one.trans_le (one_le_price ι hb)))

theorem tailFactor_ge (ι : Type*) [Fintype ι] (C σ B : ℝ) :
    46 ≤ tailFactor ι C σ B := le_add_of_nonneg_right (inv_nonneg.mpr (exp_pos _).le)

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hb : 1 ≤ B)
include H hv hb

/-- The arithmetic discrepancy estimate (dtail), for all real heights
between zero and the square of the maximum time. -/
theorem Prescription.dtail (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)
    (ht : 0 ≤ t) (ht' : t ≤ M^2) :
    prob R.plan.law (fun z ↦ t ≤ discrepancy P s z) ≤
      tailFactor ι C σ B * loss (tailRate ι σ B) t := by
  have hp := one_le_price ι hb
  have hp₀ := zero_lt_one.trans_le hp
  have hc := tailRate_pos ι H.scale.positive hb
  by_cases hh : tailStart ι C σ B ≤ t
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp ((le_div_iff₀ hp₀).mpr h₂)
    have h₅ : t / price ι B ≤ sieveParam L M := by
      exact ((div_le_self ht hp).trans ht').trans
        ((by nlinarith : M^2 ≤ 2*M^2).trans
          (time_room H.regime.length (zero_lt_one.trans_le H.scale.log_length) hm hz))
    have he := H.scale_mismatch R hv hb h₃ h₅ h₄
    rw [mul_div_cancel₀ _ hp₀.ne'] at he
    exact he.trans (mul_le_mul (tailFactor_ge ι C σ B)
      (loss_change (le_min H.regime.rate.le (by norm_num)) hp h₁) (exp_pos _).le
        (le_trans (by norm_num) (tailFactor_ge _ _ _ _)))
  refine (R.weight.bound _).trans (R.law_sum.tsum_eq.trans_le ?_)
  have ha := loss_anti hc.le ht (le_of_not_ge hh)
  have hl (x) : 0 < loss (tailRate ι σ B) x := exp_pos _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (loss (tailRate ι σ B)
    (tailStart ι C σ B))⁻¹ ≤ tailFactor ι C σ B from le_add_of_nonneg_left (by norm_num))
      (hl t).le)
  exact (inv_mul_cancel₀ (hl _).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (hl _).le))

end
end
end PolynomialVisits.Valuations
