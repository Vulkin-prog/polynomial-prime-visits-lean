module

public import PolynomialVisits.FourierRanges
public import PolynomialVisits.UniformTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Saddle points and the determinant in the individual weight -/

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

open Matrix

def velocity (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  realImage φ (shifted P (angle φ y))

def curvature (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  diffusion φ (shifted P (angle φ y))

def normalizer (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :=
  √(2*π)^Fintype.card κ * √(curvature P φ y).det

def saddleWeight (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B t : ℝ)
    (m : ∀ i, J i → Bool) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (k : κ → ℤ) :=
  exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y) /
    (√t^Fintype.card κ * normalizer P φ y)

def Saddle (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (k : κ → ℤ) (y : κ → ℝ) : Prop :=
  t • velocity P φ y = toRealVec k

section
omit [Nonempty I] [DecidableEq I] [∀ i, DecidableEq (J i)]

theorem diffusion_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → ℤ) →+ (κ → ℤ)} {b : ι → ℝ} (hφ : Function.Surjective φ) (hb : ∀ i, 0 < b i) :
    (diffusion φ b).PosDef := by
  obtain ⟨l,hl⟩ := lifts_of_surjective hφ
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    ext a c
    simp only [Matrix.transpose_apply,diffusion,Matrix.of_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  intro y hy
  rw [star_trivial,diffusion_form]
  apply sum_pos'
  · exact fun i _ ↦ mul_nonneg (hb i |>.le) (sq_nonneg _)
  have he : ∃ i, angle φ y i ≠ 0 := by
    by_contra! h
    apply hy
    funext a
    simpa [h] using (hl.represent y a).symm
  obtain ⟨i,hi⟩ := he
  exact ⟨i,mem_univ _,mul_pos (hb i) (sq_pos_of_ne_zero hi)⟩



end

section
omit [Nonempty I]

include hl in
theorem curvature_pos (hb : ∀ i, 1 ≤ slopes P i) (y : κ → ℝ) :
    (curvature P φ y).PosDef :=
  diffusion_strict (φ := φ) (b := shifted P (angle φ y))
    (fun z ↦ ⟨liftVector l z,hl.map z⟩)
    (fun i ↦ mul_pos (zero_lt_one.trans_le (hb i)) (exp_pos _))

include hl in
theorem normalizer_pos (hb : ∀ i, 1 ≤ slopes P i) (y : κ → ℝ) :
    0 < normalizer P φ y := by
  have hh := (curvature_pos hl hb y).det_pos
  unfold normalizer
  positivity

theorem normalizer_bound (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (hK : IsCompact K) : ∃ U : ℝ, 1 ≤ U ∧ ∀ y ∈ K, normalizer P φ y ≤ U := by
  have hc : Continuous (fun y ↦ curvature P φ y) := by
    apply continuous_matrix
    intro i j
    simp only [curvature,diffusion,Matrix.of_apply,shifted,angle,dotProduct]
    fun_prop
  have hd : Continuous (normalizer P φ) :=
    continuous_const.mul (hc.matrix_det.sqrt)
  obtain ⟨U,hu⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  exact ⟨max 1 U,le_max_left ..,fun y hy ↦
    (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hu y hy :
      |normalizer P φ y| ≤ U).trans (le_max_right ..))⟩

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Fintype I] in
include D in
theorem Prepared.slopes_one (i : Σ i, J i) : 1 ≤ slopes P i :=
  (D.data i.1).rates.family.positive i.2

include D hl in
theorem Prepared.weight_pos (ht : 0 < t) (m : ∀ i, J i → Bool) (y : κ → ℝ)
    (k : κ → ℤ) : 0 < saddleWeight P s L M B t m φ y k := by
  exact div_pos (exp_pos _) (mul_pos (by positivity) (normalizer_pos hl D.slopes_one y))

end

end Blocks

end
end
end PolynomialVisits
