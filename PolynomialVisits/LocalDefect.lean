module

public import PolynomialVisits.TailPrices
public import PolynomialVisits.SameShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided comparison of any selected collection of mismatched cells -/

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

omit [DecidableEq ι] in
theorem Prescription.selected_mismatch
    (H : Prescription P s S v N C σ L K u₀)
    (R : Matched P s (conditioned P s N S v) W)
    (h : T ⊆ W) (ht : initial T W)
    (hb : ∀ p ∈ T, log p ≤ L/u₀) (hs : Disjoint T S) (Q : (T → ι → ℕ) → Prop) :
    prob R.plan.law (fun z ↦ disagree P s h z ∧ Q (project h z.2)) ≤
      44 * loss (σ/2000) u₀ * prob (distribution P s T) Q +
      prob (distribution P s T) (fun a ↦ Q a ∧ exp (σ*L/100) < bill a) := by
  have hp : ∀ p ∈ T, p.Prime := fun p hp ↦ R.prime p (h hp)
  have he := event_partition R.weight (fun z ↦ disagree P s h z ∧ Q (project h z.2))
    (fun z ↦ project h z.2)
  have hw := H.scale.roots.weight hp s
  refine hasSum_le (fun a ↦ ?_) he (((hw.event Q).mul_left _).add
    (hw.event (fun a ↦ Q a ∧ exp (σ*L/100) < bill a)))
  by_cases ha' : Q a
  · have hh := (R.defect H.scale.roots h ht a).trans_le (H.defect_upper hp hb hs a)
    refine (R.weight.mono (fun _ hz' ↦ ⟨hz'.1.1,hz'.2⟩)).trans (hh.trans ?_)
    by_cases hm : exp (σ*L/100) < bill a <;> simp [Matching.part,ha',hm,flag]
  · have hh := prob_zero (f := R.plan.law)
      (H := fun z ↦ (disagree P s h z ∧ Q (project h z.2)) ∧ project h z.2 = a)
      (fun z hz' ↦ (ha' (hz'.2 ▸ hz'.1.2)).elim)
    simp [hh,Matching.part,ha']

include H hf hd ha hr hz hu h₀ hφ ht h₁ h₂ in
theorem Prescription.local_defect (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        disagree P s hT z ∧ Valuations.level φ L t m (project hT z.2) = k) ≤
      45 * loss (σ/2000) u₀ * localBound l C := by
  have H' := H.rescale h₁ h₂
  have hp : ∀ p ∈ band L M u₀, p.Prime := fun p hp ↦ R.prime p (hT hp)
  have hb : ∀ p ∈ band L M u₀, log p ≤ L/u₀ := fun _ hp ↦
    (log_le_iff_le_exp (Nat.cast_pos.mpr (mem_band.mp hp).1.pos)).mpr
      (mem_band.mp hp).2.2
  have hL := H.regime.length
  have hs := band_time (u₀ := u₀) hL ht
  have hz' := hz.trans (cutAt_anti (one_lt_exp_iff.mpr hL) ht)
  have hh := H'.selected_mismatch R hT (band_initial L M B u₀) hb
    (band_disjoint _ _ _) (fun a ↦ Valuations.level φ L t m a = k)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ √t ^ Fintype.card κ)).trans ?_
  rw [mul_add,mul_left_comm _ (44 * _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (atoma H.scale.roots H'.regime hf hd ha hr H.scale.log_length hz' hu h₀ hs hφ hp m k)
    (by unfold loss; positivity : 0 ≤ 44 * loss (σ/2000) u₀))
    (atomb H.scale.roots H'.regime hf hd ha hr H.scale.log_length hz' hu h₀ hs hφ hp hb m k)
    ).trans_eq (by ring)

end
end
end PolynomialVisits.Valuations
