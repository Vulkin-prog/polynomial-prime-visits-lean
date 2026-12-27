module

public import PolynomialVisits.SelectedMoment
public import PolynomialVisits.TiltedLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential moments on both sides of the matching -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (G : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hI : Inside L t m θ R δ)

include H hI in
theorem Prescription.active_upper (hb : 1 ≤ B) (ht' : 1 ≤ t) (htM : t ≤ M) :
    cumulant P s L t m θ (observed L M B) ≤ shellCost C R (ratioCap δ) * (8*B+12) * t := by
  have hL := H.regime.length
  have ha : observed L t B ⊆ observed L M B := by
    intro p hp
    obtain ⟨hp',hx,hy⟩ := mem_observed.mp hp
    exact mem_observed.mpr ⟨hp',(cutAt_anti (one_lt_exp_iff.mpr hL) htM).trans_lt hx,hy⟩
  have he : cumulant P s L t m θ (observed L M B \ observed L t B) = 0 := by
    refine sum_eq_zero fun p _ ↦ ?_
    obtain ⟨hp,hq⟩ := mem_sdiff.mp p.2
    obtain ⟨hp',_,hu⟩ := mem_observed.mp hp
    have hh : ¬cutAt (exp L) t < (p.val:ℝ) :=
      fun hw ↦ hq (mem_observed.mpr ⟨hp',hw,hu⟩)
    have hi : change P s p.val (primeBias L t m θ p.val) = exactMass P s p.val :=
      funext fun u ↦ by simp [change,primeBias,hh]
    rw [primeK,normalization,hi,(H.scale.roots.exact_law hp' s).tsum_eq,log_one]
  rw [cumulant_split ha,he,add_zero]
  refine le_trans (cumulant_upper H.scale.roots hI (fun _ hp ↦ (mem_observed.mp hp).1) s) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (shellCost_nonneg H.scale.roots.pos (ratioCap_lt hI.slack) R)
  exact (reciprocal_full hL hb (zero_le_one.trans ht')).trans
    (by nlinarith [mul_le_mul_of_nonneg_left ht' (by linarith : 0 ≤ B)])

def bothCosts (C A w ρ B R δ : ℝ) :=
  max (selectedCost C A w ρ B) (shellCost C R (ratioCap δ) * (8*B+12))

include H hI hv in
theorem Prescription.both_means (hB : 1 ≤ B) (ht : 1 ≤ t) (ht' : t ≤ M) (hr : 1 ≤ r)
    (hb : 4 * Fintype.card ι * B ≤ σ * r)
    (ha : r * lambdaPlus m θ ≤ A) (hw : r * tiltRadius θ ≤ w)
    (hρ : ρ < 1) (hq : ∀ p ∈ observed L t B, exp A / p ≤ ρ) (b : Bool) :
    ∃ U : ℝ, HasSum (fun z ↦ G.plan.law z *
        exp (potential L t m θ (if b then listing P s (observed L M B) z.1 else z.2))) U ∧
      U ≤ exp (bothCosts C A w ρ B R δ * t) := by
  let k := cumulant P s L t m θ (observed L M B)
  have ht₀ := zero_le_one.trans ht
  cases b
  · have hh := (G.bias_mass H.scale.roots hI).mul_right (exp k)
    simp only [Matched.bias,mul_assoc,←exp_add,k,sub_add_cancel,one_mul] at hh
    exact ⟨_,hh,exp_le_exp.mpr ((H.active_upper hI hB ht ht').trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) ht₀))⟩
  have hh := (G.charged_total L t m θ).mul_right (exp k)
  simp only [Matched.charged,tiltValue,average,div_mul_eq_mul_div,sum_mul,mul_assoc,←exp_add,
    k,sub_add_cancel] at hh
  exact ⟨_,hh,(H.selected_moment hv hB ht ht' hr hb ha hw hρ hq).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) ht₀))⟩

end Valuations

end
end
end PolynomialVisits
