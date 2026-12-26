module

public import PolynomialVisits.SteinRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual nonnegativity, fourth moments around the model rates and the proxy atoms -/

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

omit [DecidableEq ι] [Fintype ι] in
theorem shifted_nonnegative (P : ι → ℤ[X]) (s : ι → ℤ) (L α : ℝ)
    (m : ι → Bool) (j : ℕ) (z : Space ι W) (i : ι) :
    0 ≤ shiftedZ P s L α m j z i := by
  rw [shiftedZ,actual,cutSum,Finset.sum_apply]
  refine sum_nonneg fun p _ ↦ ?_
  split
  · exact Int.natCast_nonneg _
  · exact le_rfl

include H hn hj in
omit [DecidableEq ι] in
theorem Prescription.law_matched (m : ι → Bool) (j : ℕ) (h : j ∈ S) :
    PolynomialVisits.Matched (lawGrid G₂.measure (shiftedZ P s L α m j))
      (gridMean P s (conditioned P s N (frozen L M) v) L B α m j) := by
  have ht' := (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) α).trans hn
  rw [show shiftedZ (W := observed L M B) P s L α m j = actual P s L (j+α) m from rfl,
    G₂.lawGrid_eq H.regime.length ht' m]
  exact frequency_matched P s H.exists_cell L B (j+α) m

def aroundRates (P : ι → ℤ[X]) (C σ B F : ℝ) :=
  fourthPrice (Fintype.card ι) (centerCost ι C σ B) (4*|actualFourth P C σ B F|)

omit [DecidableEq ι] in
theorem aroundRates_nonneg (P : ι → ℤ[X]) (C σ B F : ℝ) :
    0 ≤ aroundRates P C σ B F := by unfold aroundRates fourthPrice; positivity

include H hv hf hz hm hα hα' hn hj hq in
omit [DecidableEq κ] in
theorem Prescription.stein_data (m : ι → Bool) :
    SteinInputs G₂.measure (ratesAt P (exp L) B α) (targetRate P)
      (shiftedZ P s L α m) S φ (atomScale (Fintype.card κ)) R₁ (aroundRates P C σ B F) := by
  have hp := H.law_matched hn hj G₂ m
  refine ⟨fun j _ ↦ Eventually.of_forall (shifted_nonnegative P s L α m j),
    fun j h ↦ (hp j h).toMassOne,fun j h ↦ ?_,
    fun j h ↦ hq.peak (target_linear hf j (mem_Icc.mp (hj h)).1)⟩
  have h' := mem_Icc.mp (hj h)
  have ht' : (j:ℝ)+α ∈ Set.Icc (1:ℝ) M :=
    ⟨le_add_of_le_of_nonneg (by exact_mod_cast h'.1) hα,
     (add_le_add_left (Nat.cast_le.mpr h'.2) α).trans hn⟩
  have hh' := arithmetic_fourth_time (H.frequency_fourth hv hm hz hf ht' m) h'.1 hα hα'
  refine Fourth.shift (m := fun i ↦
    (gridMean P s (conditioned P s N (frozen L M) v) L B α m j i:ℝ))
    (hp j h).toMassOne ?_ (by exact_mod_cast h'.1 : 1 ≤ (j:ℝ))
      (fun i ↦ H.mean_rate hv hf.base hm hz ht'.2 m i)
  rw [show shiftedZ (W := observed L M B) P s L α m j = actual P s L (j+α) m from rfl,
    G₂.lawGrid_eq H.regime.length ht'.2 m]
  exact hh'

include H hf hz hα hα' hn hj hs' in
omit [DecidableEq ι] in
theorem Prescription.near_target :
    NearRates (ratesAt P (exp L) B α) (targetRate P) (core S a₀ d A L α)
      (1/8) (F+slopeCeiling P) := by
  refine ⟨by linarith [hf.pos,one_le_ceiling P],fun j h ↦ ?_,fun j h i ↦ ?_,fun j h i ↦ ?_⟩
  · have hh' : (64:ℝ) ≤ j := by exact_mod_cast hs'.trans (mem_filter.mp h).2.1
    linarith
  · have hh' := mul_le_mul_of_nonneg_right (hf.family.positive i) (Nat.cast_nonneg (α := ℝ) j)
    rw [targetRate_real]
    linarith
  · have hL := one_lt_exp_iff.mpr H.regime.length
    have hj' := mem_Icc.mp (hj (mem_filter.mp h).1)
    have he := hf.on_grid hL hα hα' hj'.1 (hz.trans (cutAt_anti hL
      ((add_le_add_left (Nat.cast_le.mpr hj'.2) α).trans hn)))
    rw [abs_sub_comm]
    exact targetRate_close he i

end
end
end PolynomialVisits.Valuations
