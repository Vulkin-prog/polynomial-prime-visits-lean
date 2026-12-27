module

public import PolynomialVisits.TransformBall
public import PolynomialVisits.GaussDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian decay with the local prefactor at every level -/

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

variable [Nonempty I] {C d : ℝ}

def displacement (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (k : κ → ℤ) := toRealVec k - t • realImage φ (slopes P)

def atomPenalty (P : ∀ i, J i → ℤ[X]) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (t : ℝ) (k : κ → ℤ) :=
  min (euclid (displacement P φ t k) ^ 2 / t) (euclid (displacement P φ t k))

def atomDecay (P : ∀ i, J i → ℤ[X]) (c : Constants I) (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    (σ B : ℝ) := bernstein (innerRadius φ σ B) |curve P c φ| / 2

def GaussianBound (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (C d : ℝ) :=
  ∀ b : Bool, ∀ k : κ → ℤ,
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦ planLevel P s L M B t m φ b z = k) ≤
      C * exp (-(d * atomPenalty P φ t k))

include D in
omit [Nonempty I] in
theorem Prepared.gaussian_atom
    (ht : 1 ≤ t) (ht' : t ≤ M) (hC : 0 ≤ C)
    (hb : ∀ y, ‖y‖ ≤ innerRadius φ σ B →
      Inside L t (joinBlocks m) (angle φ y) R δ ∧ ExponentialLaw G t m φ y C d) :
    GaussianBound G t m φ (C * exp (expense J c)) (atomDecay P c φ σ B) := by
  intro b k
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨y,hy,hz⟩ := bernstein_direction (innerRadius_pos φ σ B) (abs_nonneg (curve P c φ))
    ht₀ (displacement P φ t k)
  obtain ⟨hi,hl⟩ := hb y hy
  have hu := D.quadratic_bound ht ht' hi hy
  have hh := hl.2.2.2.2 0 le_rfl (sq_nonneg t) b k
  simp only [discrepancy_nonnegative,and_true,mul_zero,zero_mul,sub_zero] at hh
  refine hh.trans ?_
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [exp_le_exp,atomDecay,atomPenalty,displacement]
  rw [displacement,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hz
  linarith only [hu,hz,mul_le_mul_of_nonneg_right (le_abs_self (curve P c φ))
    (mul_nonneg ht₀.le (sq_nonneg ‖y‖))]

/-- The uniform estimate uses no hypothesis on a compact set of tilts. For the arithmetic
and model laws it includes the factor t^(-d/2), also when the displacement exceeds t. -/
theorem gaussian_tail [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ) :
    ∃ T V C d : ℝ, 32 ≤ V ∧ 0 < C ∧ 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧
        ∀ G : Coupling P s v₀ N L M B, ∀ t, V ≤ t → t ≤ M →
          GaussianBound G t m φ C d := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  let K := Metric.closedBall (0 : κ → ℝ) (innerRadius φ σ B)
  have hK : IsCompact K := isCompact_closedBall _ _
  have mem (y : κ → ℝ) : y ∈ K ↔ ‖y‖ ≤ innerRadius φ σ B := by
    rw [show K = _ from rfl,Metric.mem_closedBall,dist_zero_right]
  have hd : ∀ y ∈ K, Domain σ B 2 m (angle φ y) := fun y h ↦
    small_domain hσ hB ((mem y).mp h)
  obtain ⟨R,δ,_,_,_,_,_,_,_,hI⟩ := compact_deeper φ hK Nat.prime_two hd
  obtain ⟨V,C,d,hV,hC,_,hf⟩ := uniform_mgf P c H hσ hB hφ hK Nat.prime_two hd
  refine ⟨T,V,C * exp (expense J c),atomDecay P c φ σ B,hV,by positivity,
    half_pos (bernstein_pos (innerRadius_pos ..) (abs_nonneg _)),?_⟩
  filter_upwards [hc] with L hL
  intro s v₀ N M hs ht
  have D := hL hs ht
  refine ⟨D.coupling,fun G t h h' ↦ ?_⟩
  have hp : InRange 2 L t := fun _ h _ ↦ h.two_le
  exact D.gaussian_atom G (R := R) (δ := δ) (d := d) (by linarith : 1 ≤ t) h' hC.le
    (fun y hy ↦ ⟨(hI L t hp y ((mem y).mpr hy)).room,hf D G t h h' hp y ((mem y).mpr hy)⟩)

end Blocks

end
end
end PolynomialVisits
