module

public import PolynomialVisits.LocalLaws
public import PolynomialVisits.SteinAll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic reference and empirical means at Poisson scale -/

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
  (hq : PoissonBounds φ (slopeCeiling P) (F+slopeCeiling P) R₁)

open MeasureTheory ProbabilityTheory
variable {R₂ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₂ : WithCounts R₂) (hs : 16 ≤ a₀) (h₂' : 2 * (F + slopeCeiling P) ≤ a₀)
  (hh : 1 + 3 * (F + slopeCeiling P) ≤ b₀)
variable (hs' : 64 ≤ a₀) (hgood : ∀ j ∈ S, relevant d A L (j+α))

omit [Fintype ι] [DecidableEq ι] in
theorem targetRate_real (P : ι → ℤ[X]) (j : ℕ) (i : ι) :
    (targetRate P j i:ℝ) = multiplicity P i * j := by
  simp [multiplicity,targetRate]

include hf in
omit [DecidableEq ι] in
theorem target_linear (j : ℕ) (hj' : 1 ≤ j) :
    LinearRange (multiplicity P) (targetRate P j) j (slopeCeiling P) (F+slopeCeiling P) := by
  have he : 0 ≤ F+slopeCeiling P := by linarith [hf.pos,one_le_ceiling P]
  refine ⟨by exact_mod_cast hj',he,hf.family.positive,le_ceiling _,fun i ↦ ?_⟩
  simpa [targetRate_real] using he

def empiricalError (P : ι → ℤ[X]) (C σ B F : ℝ) :=
  |centerCost ι C σ B| + (F + slopeCeiling P)

omit [DecidableEq ι] in
theorem empiricalError_nonneg (P : ι → ℤ[X]) (C σ B : ℝ) (hf' : 0 ≤ F) :
    0 ≤ empiricalError P C σ B F := by
  unfold empiricalError
  linarith [abs_nonneg (centerCost ι C σ B),one_le_ceiling P]

include H hv hf hz hm hα hα' hn hj in
omit [DecidableEq ι] in
theorem Prescription.empirical_linear (m : ι → Bool) (j : ℕ) (h : j ∈ S) :
    LinearRange (multiplicity P)
      (gridMean P s (conditioned P s N (frozen L M) v) L B α m j)
      j (slopeCeiling P) (empiricalError P C σ B F) := by
  have hj' := mem_Icc.mp (hj h)
  have hL := one_lt_exp_iff.mpr H.regime.length
  have he := hf.on_grid hL hα hα' hj'.1 (hz.trans (cutAt_anti hL
    ((add_le_add_left (Nat.cast_le.mpr hj'.2) α).trans hn)))
  refine ⟨he.start,empiricalError_nonneg _ _ _ _ hf.pos,he.slope,he.bound,fun i ↦ ?_⟩
  have hb := (add_le_add_left (Nat.cast_le.mpr hj'.2) α).trans hn
  exact (abs_sub_le _ (ratesAt P (exp L) B α i j:ℝ) _).trans
    (add_le_add ((H.mean_rate hv hf.base hm hz hb m i).trans (le_abs_self _)) (he.close i))

include H hv hf hz hm hα hα' hn hj in
omit [DecidableEq ι] in
theorem Prescription.mean_ratio (m : ι → Bool) (j : ℕ) (h : j ∈ S) (i : ι) :
    0 < (targetRate P j i:ℝ) ∧
    (gridMean P s (conditioned P s N (frozen L M) v) L B α m j i:ℝ) ≤
      (slopeCeiling P + empiricalError P C σ B F) * (targetRate P j i:ℝ) := by
  have hb := H.empirical_linear hv hf hz hm hα hα' hn hj m j h
  have hx : (j:ℝ) ≤ targetRate P j i := by
    rw [targetRate_real]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (hb.slope i)
  exact ⟨zero_lt_one.trans_le (hb.start.trans hx),(hb.upper i).trans
    (mul_le_mul_of_nonneg_left hx (by linarith [one_le_ceiling P,hb.pos]))⟩

end
end
end PolynomialVisits.Valuations
