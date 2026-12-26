module

public import PolynomialVisits.ProjectedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic inputs to the two projected local estimates -/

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
variable {a₀ n₀ b₀ : ℕ} (hm : 32 ≤ M)
  (hα : 0 ≤ α) (hα' : α ≤ 1) (hn : (n₀:ℝ) + α ≤ M)
variable {R₀ : Matched P s E (observed L M B)}
  (G₀ : WithCounts R₀) {J₀ : ℕ} {R₁ : ℝ} {a : κ → ℤ}
  (hj : S ⊆ Icc 1 n₀) (hκ : 0 < Fintype.card κ)
  (hq : PoissonBounds φ (slopeCeiling P) (2 * (F+slopeCeiling P)) R₁)

open MeasureTheory ProbabilityTheory
variable {R₂ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₂ : WithCounts R₂) (hs : 16 ≤ a₀) (h₂' : 2 * (F + slopeCeiling P) ≤ a₀)
  (hh : 1 + 3 * (F + slopeCeiling P) ≤ b₀)

include H hv hf hd ha hr hz hφ hα hn hj in
theorem Prescription.grid_peak (m : ι → Bool) (j : ℕ) (h : j ∈ S) (k : κ → ℤ) :
    atomScale (Fintype.card κ) j *
      G₂.measure.real {z | φ (shiftedZ P s L α m j z) = k} ≤
        peakCost l C σ A B F := by
  have ht' := (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) α).trans hn
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sqrt_nonneg (j:ℝ)) (sqrt_le_sqrt (le_add_of_nonneg_right hα))
      (Fintype.card κ)) measureReal_nonneg) ?_
  have he : shiftedZ (W := observed L M B) P s L α m j = actual P s L (j+α) m := rfl
  rw [he,G₂.projected_eq ht' H.regime.length m]
  exact H.actual_peak hv hf hd ha hr hz hφ ht' m k

def transportCost (P : ι → ℤ[X]) (φ : (ι → ℤ) →+ (κ → ℤ))
    (l : κ → ι → ℤ) (C σ A B F R₁ : ℝ) (a₀ b₀ : ℕ) :=
  transferPrice φ b₀ (1/8) (slopeCeiling P + (F + slopeCeiling P))
    (momentCost ι C σ B) (shiftCost ι C σ B A) (peakCost l C σ A B F) R₁ (a₀+11)

def levelGaussianCost (P : ι → ℤ[X]) (φ : (ι → ℤ) →+ (κ → ℤ))
    (l : κ → ι → ℤ) (F : ℝ) :=
  (gaussianPrice φ l (slopeCeiling P) (F + slopeCeiling P))^2 * errorSeries

def unweightedCost (P : ι → ℤ[X]) (φ : (ι → ℤ) →+ (κ → ℤ))
    (l : κ → ι → ℤ) (C σ A B F R₁ : ℝ) (a₀ b₀ : ℕ) :=
  2 * (transportCost P φ l C σ A B F R₁ a₀ b₀ + levelGaussianCost P φ l F)

def weightedCost (P : ι → ℤ[X]) (φ : (ι → ℤ) →+ (κ → ℤ))
    (l : κ → ι → ℤ) (C σ A B F R₁ : ℝ) (a₀ b₀ : ℕ) :=
  2 * (levelGaussianCost P φ l F + 2 * (transportCost P φ l C σ A B F R₁ a₀ b₀ +
    visitPrice φ R₁ (slopeCeiling P) (F+slopeCeiling P)))

end
end
end PolynomialVisits.Valuations
