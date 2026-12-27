module

public import PolynomialVisits.TiltedLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two tilted local estimates in Proposition 3.1 for a single integer -/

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
variable (ht₀ : sieveThreshold J (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)
  (hδ : ∀ u : ℝ, 1 ≤ u → u ≤ t^2 → 2 * rankin u L ≤ δ)

variable {y : κ → ℝ} (hY : Inside L t m (angle φ y) R δ)

include H hv hf hd ha hr hz h₀ hφ ht hj hJ ht₀ hx hx' hδ hY in
theorem Prescription.model_tiltlocal (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob G.plan.law (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z) ≤
      tiltPeak l J C R δ σ B *
        exp (cumulant P s L t m (angle φ y) (observed L M B) - toRealVec k ⬝ᵥ y -
          tailRate ι σ B/4 * x * log (2+x)) := by
  let b := toRealVec k ⬝ᵥ y - cumulant P s L t m (angle φ y) (observed L M B)
  let Q := fun z : ℕ × ListSpace ι (observed L M B) ↦
    Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z
  have he : exp b * prob G.plan.law Q = prob (G.bias L t m (angle φ y)) Q := by
    refine ((G.weight.event Q).mul_left (exp b)).unique
      (((G.bias_weight H.scale.roots hY).event Q).congr_fun fun z ↦ ?_)
    by_cases hz' : Q z
    · simp only [part,ite_eq_left hz',Matched.bias,potential_proj,hz'.1,b,mul_comm]
    simp [part,hz']
  have hu := H.tilted_model G hv hf hd ha hr hz h₀ hφ ht hY hj hJ ht₀ hx hx' hδ k
  apply le_of_mul_le_mul_left _ (exp_pos b)
  rw [mul_left_comm,he]
  refine hu.trans_eq ?_
  rw [mul_left_comm (exp b),←exp_add,loss]
  unfold b
  congr 2
  ring

include H hv hf hd ha hr hz h₀ hφ ht hj hJ ht₀ hx hx' hδ hY in
theorem Prescription.actual_tiltlocal (k : κ → ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hk : toRealVec k ⬝ᵥ y ≤ D*t) :
    √t ^ Fintype.card κ * prob G.plan.law (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ x ≤ discrepancy P s z) ≤
      (chargePeak l J C R δ σ B + lateCost ι κ C R σ B D) *
        exp (cumulant P s L t m (angle φ y) (observed L M B) - toRealVec k ⬝ᵥ y -
          tailRate ι σ B/4 * x * log (2+x)) := by
  let b := toRealVec k ⬝ᵥ y - cumulant P s L t m (angle φ y) (observed L M B)
  let Q := fun z : ℕ × ListSpace ι (observed L M B) ↦
    integerLevel P s φ L M B t m z.1 = k ∧ x ≤ discrepancy P s z ∧ discrepancy P s z ≤ t^2
  have he : exp b * prob G.plan.law Q = prob (G.charged L t m (angle φ y)) Q := by
    refine ((G.weight.event Q).mul_left (exp b)).unique
      (((G.charged_weight L t m (angle φ y)).event Q).congr_fun fun z ↦ ?_)
    by_cases hz' : Q z
    · have h' : Valuations.level φ L t m (listing P s (observed L M B) z.1) = k := hz'.1
      simp only [part,ite_eq_left hz',Matched.charged,tiltValue,potential_proj,h',b,mul_comm]
    simp [part,hz']
  have hu := H.charged_short G hv hf hd ha hr hz h₀ hφ ht hY hj hJ ht₀ hx hδ k
  have hv' := H.tilted_late G hv hf hz ht hY hx hx' κ (max_le_iff.mp h₀).1 hD hk
  apply le_of_mul_le_mul_left _ (exp_pos b)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (G.weight.union_le (H := Q) (K := fun z ↦ t^2 ≤ discrepancy P s z) ?_)
    (by positivity)) (exp_pos _).le) ?_
  · intro z h'
    exact (le_total (discrepancy P s z) (t^2)).imp_left fun hu' ↦ ⟨h'.1,h'.2,hu'⟩
  rw [mul_add,mul_add,mul_left_comm (exp b) _ (prob _ Q),he]
  refine (add_le_add hu hv').trans_eq ?_
  rw [←add_mul,mul_left_comm (exp b),←exp_add,loss]
  unfold b
  congr 2
  ring

end Valuations

end
end
end PolynomialVisits
