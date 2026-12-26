module

public import PolynomialVisits.BadLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local discrepancy tails for every projected model level -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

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
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι C A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold C (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*C*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)
variable (ht₀ : sieveThreshold C (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)

omit [DecidableEq ι] in
theorem discrepancy_integer (P : ι → ℤ[X]) (s : ι → ℤ) (z : ℕ × (W → ι → ℕ)) :
    ∃ n : ℕ, discrepancy P s z = n := by
  refine ⟨∑ p : W, ∑ i, ((listing P s W z.1 p i:ℤ) - z.2 p i).natAbs,?_⟩
  simp [discrepancy,distance,Nat.cast_natAbs,Int.cast_abs]

include H hf hd ha hr hz h₀ hφ ht ht₀ in
theorem Prescription.model_peak (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k) ≤ localBound l C := by
  have hL := H.regime.length
  have h32 := (max_le_iff.mp h₀).1
  have h₂ : t^2 ≤ sieveParam L M := le_trans (by nlinarith : t^2 ≤ 2*M^2)
    (time_room hL (zero_lt_one.trans_le H.scale.log_length) (h32.trans ht) hz)
  have h := (H.rescale ht₀ h₂).regime
  rw [R.second (fun a ↦ Valuations.level φ L t m a = k)]
  exact atoma H.scale.roots h hf hd ha hr H.scale.log_length
    (hz.trans (cutAt_anti (one_lt_exp_iff.mpr hL) ht)) (by nlinarith) h₀
    ((band_time hL ht).trans (band_subset hL.le hf.base h.size)) hφ R.prime m k

def localFactor (l : κ → ι → ℤ) (C σ B : ℝ) :=
  tailFactor ι C σ B * localBound l C

omit [DecidableEq ι] [DecidableEq κ] in
theorem localFactor_nonneg (l : κ → ι → ℤ) (C σ B : ℝ) :
    0 ≤ localFactor l C σ B :=
  mul_nonneg (le_trans (by norm_num) (tailFactor_ge ..)) (localBound_nonneg ..)

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' in
theorem Prescription.model_level (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z) ≤
      (2*x+1)^Fintype.card ι * (localFactor l C σ B * loss (tailRate ι σ B) x) := by
  have hp := one_le_price ι hf.base
  have hp₀ := zero_lt_one.trans_le hp
  have hc := tailRate_pos ι H.scale.positive hf.base
  have ha' := localBound_nonneg l C
  have hf' := tailFactor_ge ι C σ B
  have hw : 1 ≤ (2*x+1)^Fintype.card ι := one_le_pow₀ (by linarith)
  have h32 := (max_le_iff.mp h₀).1
  by_cases hh : tailStart ι C σ B ≤ x
  · obtain ⟨h₁',h₂'⟩ := max_le_iff.mp hh
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp ((le_div_iff₀ hp₀).mpr h₂')
    have h₅ := div_le_self hx hp
    have h₆ := (h₅.trans hx').trans (by nlinarith : t^2 ≤ 2*M^2)
    have h₇ := h₆.trans (time_room H.regime.length
      (zero_lt_one.trans_le H.scale.log_length) (h32.trans ht) hz)
    have he := H.badlevel R hv hf hd ha hr hz
      ((h₅.trans hx').trans (by nlinarith : t^2 ≤ 2*t^2)) h₀ hφ ht h₃ h₇ h₄ m k
    rw [mul_div_cancel₀ _ hp₀.ne'] at he
    refine he.trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith : 2*(x/price ι B)+1 ≤ 2*x+1) _) ?_
      (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) ha') (by positivity))
    rw [localFactor,mul_right_comm (tailFactor ..)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hf'
      (loss_change (le_min H.regime.rate.le (by norm_num)) hp h₁')
      (exp_pos _).le (by linarith)) ha'
  refine (mul_le_mul_of_nonneg_left (R.weight.mono (fun _ hz' ↦ hz'.1))
    (by positivity : 0 ≤ √t ^ Fintype.card κ)).trans
    ((H.model_peak R hf hd ha hr hz h₀ hφ ht ht₀ m k).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_left
    (mul_nonneg (localFactor_nonneg ..) (exp_pos _).le) hw)
  rw [localFactor,mul_right_comm]
  apply le_mul_of_one_le_left ha'
  have hl' (x) : 0 < loss (tailRate ι σ B) x := exp_pos _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (loss (tailRate ι σ B)
    (tailStart ι C σ B))⁻¹ ≤ tailFactor ι C σ B from le_add_of_nonneg_left (by norm_num))
      (hl' x).le)
  exact (inv_mul_cancel₀ (hl' _).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (loss_anti hc.le hx (le_of_not_ge hh))
      (inv_nonneg.mpr (hl' _).le))

end
end
end PolynomialVisits.Valuations
