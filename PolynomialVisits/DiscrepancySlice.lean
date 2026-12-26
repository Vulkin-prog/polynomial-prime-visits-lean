module

public import PolynomialVisits.ModelLevel
public import PolynomialVisits.AbsorbPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving from model levels to integer levels on an exact discrepancy slice -/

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

abbrev integerLevel (P : ι → ℤ[X]) (s : ι → ℤ) (φ : (ι → ℤ) →+ (κ → ℤ))
    (L M B t : ℝ) (m : ι → Bool) (a : ℕ) :=
  level φ L t m (listing P s (observed L M B) a)

omit [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem integer_model (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool)
    (z : ℕ × ListSpace ι (observed L M B)) :
    integerLevel P s φ L M B t m z.1 =
      level φ L t m z.2 + φ (gap P s L t (score m) z) := by
  rw [integerLevel,level,level,gap,map_sub,add_sub_cancel]

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' in
theorem Prescription.exact_slice (m : ι → Bool) (k : κ → ℤ)
    (hy : 0 ≤ y) (hy' : y ≤ x) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = x) ≤
      localFactor l C σ B *
        (growthCost (Fintype.card ι + Fintype.card ι) (tailRate ι σ B) *
          loss (tailRate ι σ B/2) y) * exp (-(remainderRate (tailRate ι σ B)*x)) := by
  let Z := fun j : ι → ℤ ↦ fun z : ℕ × ListSpace ι (observed L M B) ↦
    Valuations.level φ L t m z.2 = k - φ j ∧ x ≤ discrepancy P s z
  have hc := tailRate_pos ι H.scale.positive hf.base
  have hw := localFactor_nonneg l C σ B
  have hm := H.model_level R hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' m
  refine le_trans (shift_union R.weight hx Z (by positivity : 0 ≤ √t ^ Fintype.card κ)
    (mul_nonneg (by positivity) (mul_nonneg hw (show 0 ≤ loss (tailRate ι σ B) x from (exp_pos _).le)))
    ?_ (fun j ↦ hm (k-φ j))) ?_
  · intro z hz'
    refine ⟨_,gap_shift P s L t m z hz'.2.le,?_,hz'.2.ge⟩
    rw [eq_sub_iff_add_eq]
    exact (integer_model φ L t m z).symm.trans hz'.1
  have hb' := mul_le_mul_of_nonneg_left
    (poly_loss hc hy hy' (Fintype.card ι + Fintype.card ι)) hw
  rw [pow_add] at hb'
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hb'

end
end
end PolynomialVisits.Valuations
