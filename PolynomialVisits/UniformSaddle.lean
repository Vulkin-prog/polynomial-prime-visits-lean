module

public import PolynomialVisits.SaddleShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform windows for any finite set of admissible levels -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

variable {τ w₀ d₀ C₀ : ℝ} {costs : I → ℝ} {T : Finset ℕ}
    {l : κ → (Σ i, J i) → ℤ}
variable [Nonempty I]

variable [DecidableEq κ] (hl : Lifts φ l)
variable {K : Set (κ → ℝ)} {k k' : κ → ℤ} {V₀ C E U x₀ : ℝ}

def WindowLaw (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (K : Set (κ → ℝ)) (E d C : ℝ) :=
  ∀ k y, y ∈ K → Saddle P φ t k y → FirstLevel G t m φ y k E d C

theorem uniform_saddle (P : ∀ i, J i → ℤ[X]) (c : Constants I) (H σ B : ℝ)
    (hφ : Function.Surjective φ)
    (hK : IsCompact K) (hp₀ : p₀.Prime)
    (hreg : ∀ y ∈ K, lambdaPlus (joinBlocks m) (angle φ y) < log p₀) :
    ∃ T E C : ℝ, 32 ≤ T ∧ 0 ≤ E ∧ 0 ≤ C ∧
      ∀ {s v₀ N L M}, Prepared P s v₀ N H σ B L M c →
        ∀ (G : Coupling P s v₀ N L M B), ∀ t, T ≤ t → t ≤ M → InRange p₀ L t →
          4*C ≤ √t ∧ 8*C / jointRate J σ B ≤ t^2 ∧
          WindowLaw G t m φ K E (jointRate J σ B) C := by
  obtain ⟨R,δ,_,_,_,hU⟩ := compact_projection φ hK hp₀ hreg
  obtain ⟨V,hV,hv⟩ := compact_radius hK
  obtain ⟨U,hu,hN⟩ := normalizer_bound P φ hK
  obtain ⟨r,hr⟩ := schemes.{u,v,w,u} hφ
  choose ll hll using fun i ↦ lifts_of_surjective (r i).onto
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  let a := inversionFee J c B R δ φ l
  let b := localFee (r := r) c ll κ σ B R δ (speedCap P R)
  let e := latePeak J c κ σ B R (speedCap P R)
  let f := kernelPrice κ (jointDecay J c R δ l) 1
  let C := (|a|+|b|+|e|+|f|)*U
  have hc : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans hu)
  let T := max (max (threshold J c σ B R δ) (poolClock J c B 0))
    (max ((4*C)^2) (8*C/jointRate J σ B))
  have hT : 32 ≤ T := (le_max_left 32 (1/δ)).trans ((threshold_base ..).trans
    ((le_max_left ..).trans (le_max_left ..)))
  refine ⟨T,V*columnBudget φ,C,hT,mul_nonneg hV (columnBudget_pos _).le,hc,?_⟩
  intro s v₀ N L M D G t ht ht' hp
  have h32 := hT.trans ht
  unfold T at ht
  obtain ⟨hh,hj⟩ := max_le_iff.mp ht
  obtain ⟨ht₀,ht₁⟩ := max_le_iff.mp hh
  obtain ⟨ht₂,ht₃⟩ := max_le_iff.mp hj
  refine ⟨le_sqrt_of_sq_le ht₂,ht₃.trans (by nlinarith),fun k y hy hk ↦ ?_⟩
  have hu' := normalizer_pos hl D.slopes_one y
  have hh (g : ℝ) (hg : g ≤ |a|+|b|+|e|+|f|) : g * normalizer P φ y ≤ C :=
    mul_le_mul hg (hN y hy) hu'.le (by positivity)
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have he := abs_nonneg e
  have hf := abs_nonneg f
  have hi := hU L t hp y hy
  exact ⟨D.point G hl (hr _) hll ht₀ ht' hi hk ht₁ (hv y hy) hc
      (hh a (by linarith [le_abs_self a])) (hh b (by linarith [le_abs_self b]))
      (hh e (by linarith [le_abs_self e])),
    D.saddle_shift G hl ht₁ ht' hi (hh f (by linarith [le_abs_self f])) k⟩

def onLevel (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (b : Bool) (k : κ → ℤ) :=
  prob G.coupled (fun z ↦ planLevel P s L M B t m φ b z = k)

def inLevels (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (S : Finset (κ → ℤ)) :=
  prob G.coupled (fun z ↦ planLevel P s L M B t m φ true z ∈ S)

def AllSaddles (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (K : Set (κ → ℝ)) (S : Finset (κ → ℤ)) (v : (κ → ℤ) → κ → ℝ) :=
  ∀ k ∈ S, v k ∈ K ∧ Saddle P φ t k (v k)

variable {d : ℝ}

def windowWeight (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (v : (κ → ℤ) → κ → ℝ) :=
  fun k ↦ saddleWeight P s L M B t m φ (v k) k

omit [Nonempty I] in
theorem WindowLaw.individual (W : WindowLaw G t m φ K E d C)
    (ht : 4*C ≤ √t) (ht' : 8*C/d ≤ t^2) (hy : y ∈ K) (hk : Saddle P φ t k y) :
    let w := saddleWeight P s L M B t m φ y k
    √t * |onLevel G t m φ false k - w| ≤ C * w ∧
    onLevel G t m φ true k ≤ C * w ∧
    w ≤ 2 * prob G.coupled (fun z ↦ planLevel P s L M B t m φ true z - k ∈
      shiftBox κ (columnBudget φ*(8*C/d))) := by
  have hh := (W k y hy hk).1
  exact ⟨hh.local_error,hh.upper,hh.ball (plan_path G m t φ) ht ht'⟩

omit [Nonempty I] in
theorem WindowLaw.boundary (W : WindowLaw G t m φ K E d C) (ht : 0 < t)
    {A : Finset (κ → ℤ)} {v : (κ → ℤ) → κ → ℝ} (ha : AllSaddles P φ t K A v) :
    let w := windowWeight P s L M B t m φ v
    |inLevels G t m φ A - ∑ k ∈ A, w k| ≤
      C / √t * (∑ k ∈ A, w k) + edgePrice κ (columnBudget φ) E d C * ∑ k ∈ edge A, w k :=
  (plan_path G m t φ).boundary ht (S := A) (f := windowWeight P s L M B t m φ v)
    (fun k hk ↦ (W k _ (ha k hk).1 (ha k hk).2).1)

end Blocks

end
end
end PolynomialVisits
