module

public import PolynomialVisits.IntegerTails
public import PolynomialVisits.EmpiricalDistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual maximal atoms at arbitrary surjective projections for all thresholds -/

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

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' in
theorem Prescription.model_local (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z) ≤
      localFactor l C σ B * growthCost (Fintype.card ι) (tailRate ι σ B) *
        loss (tailRate ι σ B/2) x := by
  have hc := tailRate_pos ι H.scale.positive hf.base
  refine (H.model_level R hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' m k).trans ?_
  rw [mul_left_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((poly_loss hc hx le_rfl _).trans
    (mul_le_of_le_one_right (mul_nonneg (growthCost_nonneg hc _) (exp_pos _).le)
      (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (remainderRate_pos hc).le hx))))) (localFactor_nonneg ..)

def projectedFreq (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (k : κ → ℤ) :=
  average E (fun a ↦ flag (φ (vector P s L B t m a) = k))

def peakTime (ι : Type*) [Fintype ι] (C σ A B F : ℝ) :=
  max (onset ι C A B F) (sieveThreshold C (σ/2000))

def peakCost (l : κ → ι → ℤ) (C σ A B F : ℝ) :=
  max (√(peakTime ι C σ A B F) ^ Fintype.card κ)
    (middleCost l C σ B + farCost ι κ C σ B)

omit [DecidableEq ι] [DecidableEq κ] in
theorem peakCost_nonneg (l : κ → ι → ℤ) (C σ A B F : ℝ) :
    0 ≤ peakCost l C σ A B F := le_max_of_le_left (by positivity)

include H hv hf hd ha hr hz hφ ht in
theorem Prescription.actual_peak (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * projectedFreq P s (conditioned P s N (frozen L M) v)
        L B t m φ k ≤ peakCost l C σ A B F := by
  obtain ⟨R'⟩ := H.matched (W := observed L M B) (fun _ hp ↦ (mem_observed.mp hp).1)
  let Y := fun a ↦ integerLevel P s φ L M B t m a = k
  have he : projectedFreq P s (conditioned P s N (frozen L M) v)
      L B t m φ k = prob R'.plan.law (fun z ↦ Y z.1) := by
    rw [R'.first Y,projectedFreq]
    exact congrArg (average _) (funext fun a ↦ congrArg flag
      (congrArg (fun u ↦ φ u = k) (readCounts_eq H.regime.length ht P s m a).symm))
  rw [he]
  by_cases hlate : peakTime ι C σ A B F ≤ t
  · obtain ⟨h₁',h₂'⟩ := max_le_iff.mp hlate
    have hu' := h₂'.trans (show t ≤ t^2 by nlinarith [(max_le_iff.mp h₁').1])
    have hh := H.integer_level R' hv hf hd ha hr hz h₁' hφ ht hu' le_rfl (sq_nonneg t) m k
    simp only [loss,mul_zero,zero_mul,neg_zero,exp_zero,mul_one] at hh
    refine le_max_of_le_right (le_trans ?_ hh)
    exact mul_le_mul_of_nonneg_left
      (R'.weight.mono (fun _ h' ↦ ⟨h',distance_nonneg ..⟩)) (by positivity)
  refine le_max_of_le_left ?_
  exact (mul_le_of_le_one_right (by positivity)
    ((R'.weight.bound _).trans_eq R'.law_sum.tsum_eq)).trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (le_of_not_ge hlate)) _)

end
end
end PolynomialVisits.Valuations
