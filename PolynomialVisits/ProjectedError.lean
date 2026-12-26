module

public import PolynomialVisits.SteinLaw
public import PolynomialVisits.Unweighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summed square variation and rescaled square mass error at the empirical mean -/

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
variable {R₃ : ℝ} (qu : PoissonBounds φ (slopeCeiling P) (empiricalError P C σ B F) R₃)
    (h₃ : 8 * momentCost ι C σ B ≤ a₀)

def gridError (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) : ℂ :=
  ((projectedFreq P s E L B (j+α) m φ k -
    pushMass φ (qMass (gridMean P s E L B α m j)) k : ℝ):ℂ)

def ErrorOn (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (S : Finset ℕ) (Q : ℝ) :=
  (∀ j ∈ S, Summable (gridError P s E L B α m φ j)) ∧
  ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (gridError P s E L B α m φ j) ≤ Q

include H hv hf hd ha hr hz hφ hm hα hα' hn hj hs h₂' hh hgood qu h₃ in
theorem Prescription.unwl2 (m : ι → Bool) :
    ErrorOn P s (conditioned P s N (frozen L M) v) L B α m φ S
      ((2+peakCost l C σ A B F+R₃) * 2 *
        entropyCost P C σ B F A (peakCost (identityLift ι) C σ A B F) a₀ b₀) := by
  obtain ⟨R',⟨G'⟩⟩ := H.construct B
  let Z := shiftedZ (W := observed L M B) P s L α m
  let E := conditioned P s N (frozen L M) v
  let u := gridMean P s E L B α m
  have he := H.entropy hv hf hd ha hr hz hm hα hα' hn m hs h₂' hh h₃ hj hgood
  have ht' (j : ℕ) (h : j ∈ S) : (j:ℝ)+α ≤ M :=
    (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) α).trans hn
  have hw (j : ℕ) (h : j ∈ S) : lawGrid G'.measure (Z j) = gridFreq P s E L B α m j :=
    G'.lawGrid_eq H.regime.length (ht' j h) m
  have hp := H.grid_peak hv hf hd ha hr hz hφ hα hn hj G' m
  have hd' := qu.unweighted (μ := G'.measure) (Z := Z) (m := u)
    (fun _ _ ↦ Measurable.of_discrete)
    (fun j _ ↦ Eventually.of_forall (shifted_nonnegative P s L α m j))
    (H.law_matched hn hj G' m) (H.empirical_linear hv hf hz hm hα hα' hn hj m)
    (peakCost_nonneg ..) hp
    (fun j h ↦ by rw [hw j h]; exact he.1 j h)
    ((sum_congr rfl (fun j h ↦ congrArg (fun p ↦ KL p (poissonWeight (u j)))
      (hw j h))).trans_le he.2.2.1)
  have he' (j : ℕ) (h : j ∈ S) :
      unweightedGap G'.measure Z u φ j = gridError P s E L B α m φ j := by
    funext k
    unfold unweightedGap gridError
    rw [←G'.projected_eq (ht' j h) H.regime.length m]
    rfl
  refine ⟨fun j h ↦ (he' j h) ▸ hd'.1 j h,le_trans (le_of_eq (sum_congr rfl ?_)) hd'.2⟩
  intro j h
  rw [he' j h]

/-- Equation (unwl2) with the additional sum of squared variation norms. -/
theorem unwl2 [LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ' : Function.Surjective φ) (D₀ : ℝ) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∀ {n₀ : ℕ} {α : ℝ} {S : Finset ℕ}, 0 ≤ α → α ≤ 1 → (n₀:ℝ)+α ≤ M →
      S ⊆ Icc 1 n₀ →
      (∀ j ∈ S, L^2 ≤ cutAt (exp L) (j+α) ∨ ∃ d, Carrier P s d ∧ log d ≤ D₀) →
      ∀ m : ι → Bool, ErrorOn P s (conditioned P s N (frozen L M) v) L B α m φ S Q := by
  obtain ⟨C,A,F,K,T,ha',hu'⟩ := uniform_setting hP hH hσ hB
  obtain ⟨l,hφ⟩ := lifts_of_surjective hφ'
  obtain ⟨R₃,qu⟩ := poisson_bounds hφ' (slopeCeiling P) (empiricalError P C σ B F)
  let a₀ := max 16 (max ⌈2*(F+slopeCeiling P)⌉₊ ⌈8 * momentCost ι C σ B⌉₊)
  let b₀ := ⌈1+3*(F+slopeCeiling P)⌉₊
  let D := max A D₀
  have haD : 0 ≤ D := ha'.trans (le_max_left ..)
  refine ⟨(2+peakCost l C σ D B F+R₃) * 2 *
    entropyCost P C σ B F D (peakCost (identityLift ι) C σ D B F) a₀ b₀,T,?_⟩
  filter_upwards [hu',eventually_ge_atTop (1:ℝ)] with L hl hL
  intro s v N M H hm' n₀ α S hα hα' hn hj hw m
  have hc := hl H hm'
  have he : ∃ d, Carrier P s d ∧ log d ≤ D*L ∧ ∀ j ∈ S, relevant d D L (j+α) := by
    by_cases h : ∃ d, Carrier P s d ∧ log d ≤ D₀
    · obtain ⟨d,hd,hd'⟩ := h
      have hh := hd'.trans (le_max_right A D₀)
      exact ⟨d,hd,hh.trans (le_mul_of_one_le_right haD hL),fun _ _ ↦ Or.inr hh⟩
    obtain ⟨d,hd,hd'⟩ := hc.carrier
    exact ⟨d,hd,hd'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hL)),
      fun j hj' ↦ Or.inl ((hw j hj').resolve_right h)⟩
  obtain ⟨d,hd,hr',hw'⟩ := he
  exact hc.sample.unwl2 H.bounded hc.rates hd haD hr' H.cutoff hφ hc.size
    hα hα' hn hj (le_max_left ..) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_max_left ..) (le_max_right ..)))) (Nat.le_ceil _) hw' qu
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_max_right ..) (le_max_right ..)))) m

end
end
end PolynomialVisits.Valuations
