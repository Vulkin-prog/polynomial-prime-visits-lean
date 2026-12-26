module

public import PolynomialVisits.SteinComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both alternatives of the arithmetic Stein theorem on the original sample -/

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
variable {f₁ : ℕ → ℂ}
  (hf₁ : ∀ a ∈ conditioned P s N (frozen L M) v, ‖f₁ a‖ ≤ 1)

def weightedDensity (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (f : ℕ → ℂ) (j : ℕ) (x : ι → ℤ) :=
  complexMean E (fun y ↦ if vector P s L B (j+α) m y = x then f y else 0)

def SteinOn (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (φ : (ι → ℤ) →+ (κ → ℤ)) (S : Finset ℕ) (Q R : ℝ) :=
  ∀ f : ℕ → ℂ, (∀ a ∈ E, ‖f a‖ ≤ 1) → ∀ i : ι,
    let Δ := fun j ↦ delta i (weightedError P s E L B α m f j)
    let D' := fun j ↦ stein i (targetRate P j i) (weightedDensity P s E L B α m f j)
    (∀ j ∈ S, Summable (Δ j) ∧ Summable (D' j)) ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (Δ j)) ≤ Q ∧
    ∑ j ∈ S, lawCost (atomScale (Fintype.card κ) j) (pushMass φ (D' j)) ≤ R

omit [DecidableEq ι] in
theorem WithCounts.density (hL : 0 < L) (ht' : (J₀:ℝ)+α ≤ M)
    (m : ι → Bool) (f : ℕ → ℂ) :
    weightedLaw G₀.measure (fun z ↦ f z.1.1) (shiftedZ P s L α m J₀) =
      weightedDensity P s E L B α m f J₀ := by
  funext x
  rw [show shiftedZ (W := observed L M B) P s L α m J₀ = actual P s L (J₀+α) m from rfl,
    G₀.atom f m x,weightedDensity]
  simp_rw [readCounts_eq hL ht']

include H hv hf hd ha hr hz hφ hm hα hα' hn hj hq hs' h₂' hh hgood in
theorem Prescription.stein_law (m : ι → Bool) :
    SteinOn P s (conditioned P s N (frozen L M) v) L B α m φ S
      (differenceCost P l C σ A B F R₁ a₀ b₀) (steinCost P l C σ A B F R₁ a₀ b₀) := by
  obtain ⟨R',⟨G'⟩⟩ := H.construct B
  intro f h' i
  have he := H.stein_comparison hv hf hd ha hr hz hφ hm hα hα' hn hj hq G' h₂' hh hs' hgood
    m (G'.test f h') i
  have hb (j : ℕ) (h : j ∈ S) : (j:ℝ)+α ≤ M :=
    (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) α).trans hn
  dsimp only at he ⊢
  refine ⟨fun j h ↦ ?_,le_trans (le_of_eq (sum_congr rfl ?_)) he.2.1,
    le_trans (le_of_eq (sum_congr rfl ?_)) he.2.2⟩
  · rw [←G'.weighted_eq H.regime.length (hb j h),←G'.density H.regime.length (hb j h)]
    exact he.1 j h
  · intro j h
    rw [G'.weighted_eq H.regime.length (hb j h)]
  · intro j h
    rw [G'.density H.regime.length (hb j h)]

/-- The arithmetic form of Theorem 7.2 on every allowed translated grid
for one sampled integer. The estimates hold for all coordinates at once. -/
theorem stein_law [LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ' : Function.Surjective φ) (D₀ : ℝ) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∀ {n₀ : ℕ} {α : ℝ} {S : Finset ℕ}, 0 ≤ α → α ≤ 1 → (n₀:ℝ)+α ≤ M →
      S ⊆ Icc 1 n₀ →
      (∀ j ∈ S, L^2 ≤ cutAt (exp L) (j+α) ∨ ∃ d, Carrier P s d ∧ log d ≤ D₀) →
      ∀ m : ι → Bool, SteinOn P s (conditioned P s N (frozen L M) v) L B α m φ S Q R := by
  obtain ⟨C,A,F,K,T,ha',hu'⟩ := uniform_setting hP hH hσ hB
  obtain ⟨l,hφ⟩ := lifts_of_surjective hφ'
  obtain ⟨R₁,hq⟩ := poisson_bounds hφ' (slopeCeiling P) (F+slopeCeiling P)
  let a₀ := max 64 ⌈2*(F+slopeCeiling P)⌉₊
  let b₀ := ⌈1+3*(F+slopeCeiling P)⌉₊
  let D := max A D₀
  have haD : 0 ≤ D := ha'.trans (le_max_left ..)
  refine ⟨differenceCost P l C σ D B F R₁ a₀ b₀,steinCost P l C σ D B F R₁ a₀ b₀,T,?_⟩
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
  exact hc.sample.stein_law H.bounded hc.rates hd haD hr' H.cutoff hφ hc.size
    hα hα' hn hj hq ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))
    (Nat.le_ceil _) (le_max_left ..) hw' m

end
end
end PolynomialVisits.Valuations
