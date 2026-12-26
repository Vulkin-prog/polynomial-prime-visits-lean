module

public import PolynomialVisits.TwoEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local error bounds with mobile or bounded resultants -/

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
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

variable {A α : ℝ} (hd : Carrier P s d) (ha : 0 ≤ A) (hr : log d ≤ A * L)

theorem observed_mono (hl : 0 < L) (ht' : t ≤ M) :
    observed L t B ⊆ observed L M B := by
  intro p hp
  obtain ⟨hp',hx,hy⟩ := mem_observed.mp hp
  exact mem_observed.mpr ⟨hp',(cutAt_anti (one_lt_exp_iff.mpr hl) ht').trans_lt hx,hy⟩

def issueCost (ι : Type*) [Fintype ι] (C A : ℝ) := linkCost ι C * (2+2*A)

theorem issueCost_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (ha : 0 ≤ A) :
    0 ≤ issueCost ι C A := mul_nonneg (linkCost_nonneg ι hc) (by positivity)

include H hv hb hm hz hd hr in
theorem Prescription.missed_large (ht : 1 ≤ t) (ht' : t ≤ M) (hj : L^2 ≤ cutAt (exp L) t) :
    prob G₀.law (missed P s L M t) ≤
      mismatchCost ι C σ B * normalLoss (tailRate ι σ B) t + issueCost ι C A * (1/L) := by
  have hl := H.scale.length
  have hu := G₀.issues_good H.scale.roots (observed_mono (by linarith) ht') hd
    (by linarith) hr (fun p h ↦ hj.trans (mem_observed.mp h).2.1.le)
  unfold issueCost
  exact (H.displacement G₀ hv hb hm hz ht ht').trans (add_le_add le_rfl (hu.trans_eq (by ring)))

include H hv hb hm hz hd in
theorem Prescription.missed_small (ht : 1 ≤ t) (ht' : t ≤ M) (hj : log d ≤ A) :
    prob G₀.law (missed P s L M t) ≤
      mismatchCost ι C σ B * normalLoss (tailRate ι σ B) t +
      issueCost ι C A * (1/cutAt (exp L) t) := by
  have hl := H.scale.length
  have hp : 0 < cutAt (exp L) t := by unfold cutAt; positivity
  have hu := G₀.issues_total H.scale.roots (observed_mono (by linarith) ht') hd
    hp (fun p h ↦ (mem_observed.mp h).2.1.le)
  refine (H.displacement G₀ hv hb hm hz ht ht').trans (add_le_add le_rfl (hu.trans ?_))
  unfold issueCost
  rw [mul_assoc,←mul_div_assoc (2+2*A),mul_one]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hp.le)
    (linkCost_nonneg ι H.scale.roots.pos)

def relevant (d : ℕ) (A L t : ℝ) := L^2 ≤ cutAt (exp L) t ∨ log d ≤ A

include H hv hb hm hz hd ha hr in
theorem Prescription.missed_bounds (ht : 1 ≤ t) (ht' : t ≤ M)
    (hj : relevant d A L t) :
    prob G₀.law (missed P s L M t) ≤
      mismatchCost ι C σ B * normalLoss (tailRate ι σ B) t + issueCost ι C A * (1/L) +
      issueCost ι C A * (1/cutAt (exp L) t) := by
  have hg := issueCost_nonneg ι H.scale.roots.pos ha
  have hl : 0 < L := by linarith [H.scale.length]
  rcases hj with hj|hj
  · exact (H.missed_large G₀ hv hb hm hz hd hr ht ht' hj).trans
      (le_add_of_nonneg_right (by unfold cutAt; positivity))
  · exact (H.missed_small G₀ hv hb hm hz hd ht ht' hj).trans
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

end
end
end PolynomialVisits.Valuations
