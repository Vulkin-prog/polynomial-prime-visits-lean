module

public import PolynomialVisits.ActualPeak
public import PolynomialVisits.ArithmeticEntropy
public import PolynomialVisits.ArithmeticSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic entropy theorem for one integer on a translated grid -/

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

def identityLift (ι : Type*) [DecidableEq ι] (i : ι) : ι → ℤ := Pi.single i 1

omit [DecidableEq ι] [Fintype ι] in
theorem identity_frequency (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (x : ι → ℕ) :
    projectedFreq P s E L B t m (AddMonoidHom.id _) (asInt x) =
      frequency P s E L B t m x := by
  simp [projectedFreq,frequency,vector_eq,asInt_injective.eq_iff]

include H hv hf hd ha hr hz ht in
theorem Prescription.frequency_peak (m : ι → Bool) (x : ι → ℕ) :
    √t ^ Fintype.card ι * frequency P s (conditioned P s N (frozen L M) v)
        L B t m x ≤ peakCost (identityLift ι) C σ A B F := by
  rw [←identity_frequency]
  exact H.actual_peak hv hf hd ha hr hz (fun _ ↦ rfl) ht m (asInt x)

include H hv hf hd ha hr hz hm hα hα' hn in
theorem Prescription.entropy (m : ι → Bool) (hs : 16 ≤ a₀)
    (h₂ : 2 * (F + slopeCeiling P) ≤ a₀) (hh : 1 + 3 * (F + slopeCeiling P) ≤ b₀)
    (hl : 8 * momentCost ι C σ B ≤ a₀)
    (hj : S ⊆ Icc 1 n₀) (hw : ∀ j ∈ S, relevant d A L (j+α)) :
    EntropyOn (gridFreq P s (conditioned P s N (frozen L M) v) L B α m)
      (fun j ↦ poissonWeight (gridMean P s (conditioned P s N (frozen L M) v) L B α m j))
      S (entropyCost P C σ B F A (peakCost (identityLift ι) C σ A B F) a₀ b₀) := by
  refine H.entropy_of_peak hv hm hz hd ha hr hf hα hα' hn m hs h₂ hh hl hj hw ?_
  intro j hj' x
  have ht' := (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj hj')).2) α).trans hn
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _)
      (sqrt_le_sqrt (le_add_of_nonneg_right hα)) _)
    ((frequency_matched P s H.exists_cell L B (j+α) m).nonneg x)).trans
      (H.frequency_peak hv hf hd ha hr hz ht' m x)

/-- Uniform arithmetic form of Theorem 1.1 for one sampled integer.
A bounded common carrier suffices for the unrestricted grid.
The absolute resultant product is one such carrier when bounded. -/
theorem entropy [LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀)
    (hσ : 0 < σ) (hB : 1 ≤ B) (D₀ : ℝ) :
    ∃ Q T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∀ {n₀ : ℕ} {α : ℝ} {S : Finset ℕ}, 0 ≤ α → α ≤ 1 → (n₀:ℝ)+α ≤ M →
      S ⊆ Icc 1 n₀ →
      (∀ j ∈ S, L^2 ≤ cutAt (exp L) (j+α) ∨ ∃ d, Carrier P s d ∧ log d ≤ D₀) →
      ∀ m : ι → Bool, EntropyOn (gridFreq P s (conditioned P s N (frozen L M) v) L B α m)
        (fun j ↦ poissonWeight (gridMean P s (conditioned P s N (frozen L M) v)
          L B α m j)) S Q := by
  obtain ⟨C,A,F,K,T,ha',hu'⟩ := uniform_setting hP hH hσ hB
  let a₀ := max 16 (max ⌈2*(F+slopeCeiling P)⌉₊ ⌈8 * momentCost ι C σ B⌉₊)
  let b₀ := ⌈1+3*(F+slopeCeiling P)⌉₊
  let D := max A D₀
  have haD : 0 ≤ D := ha'.trans (le_max_left ..)
  refine ⟨entropyCost P C σ B F D (peakCost (identityLift ι) C σ D B F) a₀ b₀,T,?_⟩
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
  exact hc.sample.entropy H.bounded hc.rates hd haD hr' H.cutoff hc.size hα hα' hn m
    (le_max_left ..) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_max_left ..) (le_max_right ..)))) (Nat.le_ceil _)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_max_right ..) (le_max_right ..)))) hj hw'

end
end
end PolynomialVisits.Valuations
