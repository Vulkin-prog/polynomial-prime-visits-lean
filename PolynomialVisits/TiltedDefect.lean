module

public import PolynomialVisits.BiasedPlan
public import PolynomialVisits.BadLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The one-sided cell defect after a change of probability -/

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

variable {u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {v : ℕ → ι → ℕ} {x : ℝ}
variable {A H₀ D₀ F J : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (G : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι J A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold J (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*J*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)


variable (hI : Inside L t m θ R δ) (hj : C ≤ J)
  (hJ : tiltCost C R (ratioCap δ) ≤ 4*J) (hγ : 2 * rankin u₀ L ≤ δ)

theorem sieveThreshold_mono (hc : 0 < c) (hj : C ≤ J) :
    sieveThreshold C c ≤ sieveThreshold J c := by
  unfold sieveThreshold
  gcongr

include H hj h₁ h₂ in
omit [DecidableEq ι] in
theorem Prescription.larger_regime : Regime J (σ/2000) L u₀ :=
  regime_of_range (H.scale.roots.pos.trans hj) H.regime.rate H.scale.length
    H.scale.log_length h₁ (h₂.trans (min_le_right ..))

include H hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hI hj hJ hγ in
theorem Prescription.tilted_defect (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        (disagree P s hT z ∧ Valuations.level φ L t m (project hT z.2) = k) ∧
        height (upperList u₀ z.2) ≤ u₀) ≤
      exp (switchCost C R B * u₀) *
        (45 * loss (σ/2000) u₀ * concentration l J C R δ) := by
  have H' := H.rescale ((sieveThreshold_mono H.regime.rate hj).trans h₁) h₂
  have h := H.larger_regime h₁ h₂ hj
  have hp : ∀ p ∈ band L M u₀, p.Prime := fun p hp ↦ G.prime p (hT hp)
  have hb : ∀ p ∈ band L M u₀, log p ≤ L/u₀ := fun _ hp ↦
    (log_le_iff_le_exp (Nat.cast_pos.mpr (mem_band.mp hp).1.pos)).mpr
      (mem_band.mp hp).2.2
  have hL := H.regime.length
  have hs := band_time (u₀ := u₀) hL ht
  have hz' := hz.trans (cutAt_anti (one_lt_exp_iff.mpr hL) ht)
  have hh := H'.selected_bias hI G hT (band_initial L M B u₀) hb
    (band_disjoint _ _ _) (fun a ↦ Valuations.level φ L t m a = k)
    (switchCost C R B * u₀)
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans
    ((G.bias_weight H.scale.roots hI).mono ?_) hh) (by positivity)) ?_
  · intro z hz
    exact ⟨hz.1,upper_density H.scale.roots hI h hf.base s (upperList u₀ z.2) hz.2⟩
  rw [mul_left_comm _ (exp _),mul_add,mul_left_comm _ (44 * _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (biased_atoma H.scale.roots h hf hd ha hr H.scale.log_length hz' hu h₀ hs hφ hp hI hj hJ k)
    (by unfold loss; positivity : 0 ≤ 44 * loss (σ/2000) u₀))
    (biased_atomb H.scale.roots h hf hd ha hr H.scale.log_length hz' hu h₀ hs hφ hp
      hI hj hJ hγ hb k)).trans_eq (by ring)

omit [DecidableEq ι] in
theorem Matched.biased_union {E : Finset ℕ} (G : Matched P s E W)
    (H₀ : RootLimit P C) (hI : Inside L t m θ R δ) {H K F : ℕ × (W → ι → ℕ) → Prop}
    (h : ∀ z, z.1 ∈ E → F z → H z ∨ K z) :
    prob (G.bias L t m θ) F ≤ prob (G.bias L t m θ) H + prob (G.bias L t m θ) K := by
  refine hasSum_le (fun z ↦ ?_) ((G.bias_weight H₀ hI).event F)
    (((G.bias_weight H₀ hI).event H).add ((G.bias_weight H₀ hI).event K))
  by_cases hz : (G.bias L t m θ) z = 0
  · simp [part,hz]
  by_cases hf : F z
  · rw [part,ite_eq_left hf]
    rcases h z (G.support z (Matched.bias_support.mp hz)) hf with h₁|h₁
    · exact le_add_of_le_of_nonneg (by simp [part,h₁]) (((G.bias_weight H₀ hI).part K).pos z)
    exact le_add_of_nonneg_of_le (((G.bias_weight H₀ hI).part H).pos z) (by simp [part,h₁])
  rw [part,ite_eq_right hf]
  exact add_nonneg (((G.bias_weight H₀ hI).part H).pos z) (((G.bias_weight H₀ hI).part K).pos z)


include H hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hI hj hJ hγ in
theorem Prescription.tilted_short (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ disagree P s hT z ∧
        height (upperList u₀ z.2) ≤ u₀) ≤
      (2*u₀+1)^Fintype.card ι * (exp (switchCost C R B * u₀) *
        (45 * loss (σ/2000) u₀ * concentration l J C R δ)) := by
  let Z := fun j : ι → ℤ ↦ fun z : ℕ × (observed L M B → ι → ℕ) ↦
    (disagree P s hT z ∧ Valuations.level φ L t m (project hT z.2) = k - φ j) ∧
      height (upperList u₀ z.2) ≤ u₀
  refine shift_union (G.bias_weight H.scale.roots hI) (H.larger_regime h₁ h₂ hj).pos.le
    Z (by positivity) (mul_nonneg (exp_pos _).le (mul_nonneg (by unfold loss; positivity)
      (concentration_nonneg ..))) ?_
    (fun j ↦ H.tilted_defect G hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hT hI hj hJ hγ (k - φ j))
  intro z hz'
  refine ⟨_,short_shift L t m (upperList u₀ z.2) hz'.2.2,⟨hz'.2.1,?_⟩,hz'.2.2⟩
  rw [eq_sub_iff_add_eq]
  exact (level_split φ L t m hT z.2).symm.trans hz'.1

include H hv hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hg hI hj hJ hγ in
theorem Prescription.tilted_badlevel (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ price ι B * u₀ ≤ discrepancy P s z) ≤
      exp (switchCost C R B * u₀) * ((2*u₀+1)^Fintype.card ι *
        (46 * loss (min (σ/2000) (1/8)) u₀ * concentration l J C R δ)) := by
  have h := H.larger_regime h₁ h₂ hj
  have hs : band L M u₀ ⊆ observed L M B := band_subset h.length.le hf.base h.size
  have hm := H.tilted_short G hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hs hI hj hJ hγ k
  have he : √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
      Valuations.level φ L t m z.2 = k ∧ u₀ < height (upperList u₀ z.2)) ≤
      loss (1/8) u₀ * concentration l J C R δ := by
    rw [G.bias_second H.scale.roots hI (fun a ↦
      Valuations.level φ L t m a = k ∧ u₀ < height (upperList u₀ a))]
    exact biased_atomc H.scale.roots h hf hd ha hr H.scale.log_length
      (hz.trans (cutAt_anti (one_lt_exp_iff.mpr h.length) ht)) hu h₀ hφ
      hI hj hJ hγ ht hg k
  refine le_trans (mul_le_mul_of_nonneg_left (G.biased_union H.scale.roots hI
    (H := fun z ↦ Valuations.level φ L t m z.2 = k ∧ disagree P s hs z ∧
        height (upperList u₀ z.2) ≤ u₀)
    (K := fun z ↦ Valuations.level φ L t m z.2 = k ∧ u₀ < height (upperList u₀ z.2)) ?_)
    (by positivity : 0 ≤ √t ^ Fintype.card κ)) ?_
  · exact fun z hz' hD ↦ by
      by_cases hw : height (upperList u₀ z.2) ≤ u₀
      · exact Or.inl ⟨hD.1,by
          by_contra hn
          exact hD.2.not_gt (hv.distance_bound hs h.length h.pos z hz' hn hw),hw⟩
      exact Or.inr ⟨hD.1,lt_of_not_ge hw⟩
  rw [mul_add]
  refine (add_le_add hm he).trans ?_
  have hw : 1 ≤ (2*u₀+1)^Fintype.card ι := one_le_pow₀ (by linarith [h.pos])
  have hx := concentration_nonneg l J C R δ
  have hv' := one_le_exp_iff.mpr (mul_nonneg
    (switchCost_nonneg H.scale.roots.pos ((radius_pos θ).trans hI.size) hf.base)
    h.pos.le)
  have hv'' := one_le_mul_of_one_le_of_one_le hv' hw
  have ha' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (loss_anti_rate h.size (min_le_left (σ/2000) (1/8))) hx)
    (zero_le_one.trans hv'')
  have hb' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (loss_anti_rate h.size (min_le_right (σ/2000) (1/8))) hx)
    (zero_le_one.trans hv'')
  have hw' := le_mul_of_one_le_left (mul_nonneg (show 0 ≤ loss (1/8) u₀ from
    (exp_pos _).le) hx) hv''
  linarith only [ha',hb',hw']

end Valuations

end
end
end PolynomialVisits
