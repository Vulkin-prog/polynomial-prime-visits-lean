module

public import PolynomialVisits.ShiftBox
public import PolynomialVisits.DiscrepancyTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localizing a discrepancy without independence of the mismatch and the tail -/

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

include H hf hd ha hr hz hu h₀ hφ ht h₁ h₂ in
theorem Prescription.short_mismatch (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ disagree P s hT z ∧
        height (upperList u₀ z.2) ≤ u₀) ≤
      (2*u₀+1)^Fintype.card ι * (45 * loss (σ/2000) u₀ * localBound l C) := by
  let Z := fun j : ι → ℤ ↦ fun z ↦ disagree P s hT z ∧
    Valuations.level φ L t m (project hT z.2) = k - φ j
  refine shift_union R.weight (H.rescale h₁ h₂).regime.pos.le Z (by positivity)
    (mul_nonneg (by unfold loss; positivity) (localBound_nonneg ..)) ?_
    (fun j ↦ H.local_defect R hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hT m (k - φ j))
  intro z hz'
  refine ⟨_,short_shift L t m (upperList u₀ z.2) hz'.2.2,hz'.2.1,?_⟩
  rw [eq_sub_iff_add_eq]
  exact (level_split φ L t m hT z.2).symm.trans hz'.1

include H hv hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hg in
theorem Prescription.badlevel (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ price ι B * u₀ ≤ discrepancy P s z) ≤
      (2*u₀+1)^Fintype.card ι *
        (46 * loss (min (σ/2000) (1/8)) u₀ * localBound l C) := by
  have h := (H.rescale h₁ h₂).regime
  have hs : band L M u₀ ⊆ observed L M B := band_subset h.length.le hf.base h.size
  have hm := H.short_mismatch R hf hd ha hr hz hu h₀ hφ ht h₁ h₂ hs m k
  have he : √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
      Valuations.level φ L t m z.2 = k ∧ u₀ < height (upperList u₀ z.2)) ≤
      loss (1/8) u₀ * localBound l C := by
    rw [R.second (fun a ↦ Valuations.level φ L t m a = k ∧ u₀ < height (upperList u₀ a))]
    exact atomc H.scale.roots h hf hd ha hr H.scale.log_length
      (hz.trans (cutAt_anti (one_lt_exp_iff.mpr h.length) ht)) hu h₀ hφ ht hg m k
  refine le_trans (mul_le_mul_of_nonneg_left (R.union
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
  have hx := localBound_nonneg l C
  have ha' := mul_le_mul_of_nonneg_right
    (loss_anti_rate h.size (min_le_left (σ/2000) (1/8))) hx
  have hb' := mul_le_mul_of_nonneg_right
    (loss_anti_rate h.size (min_le_right (σ/2000) (1/8))) hx
  have hw' := le_mul_of_one_le_left (mul_nonneg (show 0 ≤ loss (1/8) u₀ from
    (exp_pos _).le) hx) hw
  linarith only [mul_le_mul_of_nonneg_left ha' (zero_le_one.trans hw),
    mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hw),hw']

end
end
end PolynomialVisits.Valuations
