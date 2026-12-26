module

public import PolynomialVisits.EntropyLaw
public import PolynomialVisits.LocalTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected arithmetic atoms and their complex weights -/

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

def weightedFreq (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (f : ℕ → ℂ) (k : κ → ℤ) :=
  complexMean E (fun a ↦ if φ (vector P s L B t m a) = k then f a else 0)

include ht in
omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem WithCounts.projected_eq (hL : 0 < L) (m : ι → Bool) (k : κ → ℤ) :
    G₀.measure.real {z | φ (actual P s L t m z) = k} =
      projectedFreq P s E L B t m φ k := by
  let Y := fun x ↦ φ (readCounts P s (observed L M B) L t m x) = k
  refine (G₀.sample_prob Y).trans ((uniform_prob E Y).trans ?_)
  unfold Y projectedFreq
  simp_rw [readCounts_eq hL ht]

include ht in
omit [DecidableEq ι] [DecidableEq κ] in
theorem WithCounts.weightedFreq_eq (hL : 0 < L) (m : ι → Bool) (f : ℕ → ℂ) (k : κ → ℤ) :
    weightedLaw G₀.measure (fun z ↦ f z.1.1) (φ ∘ actual P s L t m) k =
      weightedFreq P s E L B t m φ f k := by
  rw [weightedLaw,weightedFreq,←G₀.mean]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  have he : actual P s L t m z = vector P s L B t m z.1.1 :=
    readCounts_eq hL ht P s m z.1.1
  simp only [Set.indicator,Set.mem_ofPred_eq,Function.comp_apply,he]

def gridGap (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :=
  atomScale (Fintype.card κ) j * projectedFreq P s E L B (j+α) m φ k -
    normalProfile φ (multiplicity P) j k

def testedGap (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (f : ℕ → ℂ) (j : ℕ) (k : κ → ℤ) :=
  (atomScale (Fintype.card κ) j : ℂ) * weightedFreq P s E L B (j+α) m φ f k -
    (normalProfile φ (multiplicity P) j k : ℂ) * complexMean E f

theorem WithCounts.gridGap_eq (hL : 0 < L) (ht' : (J₀:ℝ)+α ≤ M) (m : ι → Bool) :
    gridGap P s E L B α m φ J₀ =
      localDifference G₀.measure (shiftedZ P s L α m) (multiplicity P) φ J₀ := by
  funext k
  rw [localDifference,gridGap,←G₀.projected_eq ht' hL]
  rfl

theorem WithCounts.testedGap_eq (hL : 0 < L) (ht' : (J₀:ℝ)+α ≤ M)
    (m : ι → Bool) (f : ℕ → ℂ) :
    testedGap P s E L B α m φ f J₀ =
      localWeighted G₀.measure (fun z ↦ f z.1.1) (shiftedZ P s L α m) (multiplicity P) φ J₀ := by
  funext k
  rw [localWeighted,testedGap,G₀.mean,←G₀.weightedFreq_eq ht' hL]
  rfl

end
end
end PolynomialVisits.Valuations
