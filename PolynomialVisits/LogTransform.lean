module

public import PolynomialVisits.ExponentialRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All lattice levels and comparison of the two log moment generating functions -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I]

def ExponentialLaw (G : Coupling P s v₀ N L M B) (t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) (C d : ℝ) :=
  HasSum (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ false z) ⬝ᵥ y))
    (exp (fullK P s L M B t m (angle φ y))) ∧
  Summable (fun z ↦ G.coupled z * exp (toRealVec (planLevel P s L M B t m φ true z) ⬝ᵥ y)) ∧
  0 < transform G t m φ y true ∧
  |log (transform G t m φ y true) - fullK P s L M B t m (angle φ y)| ≤ C * ‖y‖ ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ t^2 → ∀ b : Bool, ∀ k : κ → ℤ,
    √t ^ Fintype.card κ * prob G.coupled (fun z ↦
      planLevel P s L M B t m φ b z = k ∧ x ≤ totalD P s L M B z) ≤
        C * exp (fullK P s L M B t m (angle φ y) - toRealVec k ⬝ᵥ y -
          d * x * log (2+x))

theorem uniform_mgf (P : ∀ i, J i → ℤ[X]) (c : Constants I) (H : ℝ)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ)
    {K : Set (κ → ℝ)} (hK : IsCompact K) {p₀ : ℕ} (hp : p₀.Prime)
    (hd : ∀ y ∈ K, Domain σ B p₀ m (angle φ y)) :
    ∃ V C d : ℝ, 32 ≤ V ∧ 0 < C ∧ 0 < d ∧
      ∀ {s v₀ N L M}, Prepared P s v₀ N H σ B L M c →
        ∀ G : Coupling P s v₀ N L M B, ∀ t, V ≤ t → t ≤ M → InRange p₀ L t →
          ∀ y ∈ K, ExponentialLaw G t m φ y C d := by
  obtain ⟨R,δ,A,q,ρ,_,_,_,hq,hD⟩ := compact_deeper φ hK hp hd
  obtain ⟨r,hr⟩ := schemes.{u,v,w,u} hφ
  choose l hl using fun i ↦ lifts_of_surjective (r i).onto
  have he : Function.Surjective (0 : ((Σ i, J i) → ℤ) →+ (Empty → ℤ)) :=
    fun _ ↦ ⟨0,Subsingleton.elim ..⟩
  obtain ⟨r₀,h₀⟩ := schemes.{u,v,0,u} he
  choose l₀ hl₀ using fun i ↦ lifts_of_surjective (r₀ i).onto
  let F := freePeak (r := r) c l κ σ B R δ A q ρ
  let C := averageFee (r := r₀) c l₀ σ B R δ A q ρ
  let Z := ∑ i, columnSize φ i
  have hz : 0 ≤ Z := sum_nonneg fun _ _ ↦ columnSize_nn _ _
  refine ⟨threshold J c σ B R δ,1+|F|+Z*|C|,fractionalRate q (jointRate J σ B),
    (le_max_left ..).trans (threshold_base ..),by positivity,
    fractionalRate_pos hq (jointRate_pos J hσ hB),?_⟩
  intro s v₀ N L M D G t ht ht' hpL y hy
  have hU := hD L t hpL y hy
  obtain ⟨h₁,h₂,h₃⟩ := D.log_mgf G ht ht' hU hl₀ (h₀ _)
  refine ⟨D.mgf G hU.room,h₁,h₂,h₃.trans ?_,fun x hx hx' b k ↦ ?_⟩
  · have hh : tiltRadius (angle φ y) * C ≤ Z * ‖y‖ * |C| :=
      (mul_le_mul_of_nonneg_left (le_abs_self C) (radius_pos _)).trans
        (mul_le_mul_of_nonneg_right (angle_radius φ y) (abs_nonneg C))
    rw [mul_right_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (norm_nonneg _))
  exact (D.all_levels G ht ht' hx hx' hU (hr _) hl b k).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self F).trans (by
      linarith [mul_nonneg hz (abs_nonneg C)])) (exp_pos _).le)

/-- The first two conclusions of Proposition 4.2, with a larger domain. -/
theorem exponential_laws [∀ i, LinearOrder (J i)] (hP : ∀ i, Family (P i))
    (hH : 0 ≤ H) (hσ : 0 < σ) (hB : 1 ≤ B) (hφ : Function.Surjective φ)
    {K : Set (κ → ℝ)} (hK : IsCompact K) {p₀ : ℕ} (hp : p₀.Prime)
    (hd : ∀ y ∈ K, Domain σ B p₀ m (angle φ y)) :
    ∃ T V C d : ℝ, 32 ≤ V ∧ 0 < C ∧ 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s v₀ N M}, Samples P s v₀ N H σ B L M → T ≤ M →
        Nonempty (Coupling P s v₀ N L M B) ∧
        ∀ G : Coupling P s v₀ N L M B, ∀ t, V ≤ t → t ≤ M → InRange p₀ L t →
          ∀ y ∈ K, ExponentialLaw G t m φ y C d := by
  obtain ⟨c,T,hc⟩ := prepare hP hH hσ hB
  obtain ⟨V,C,d,hV,hC,hd',hU⟩ := uniform_mgf P c H hσ hB hφ hK hp hd
  refine ⟨T,V,C,d,hV,hC,hd',?_⟩
  filter_upwards [hc] with L hL
  intro s v₀ N M hs ht
  exact ⟨(hL hs ht).coupling,hU (hL hs ht)⟩

end Blocks

end
end
end PolynomialVisits
