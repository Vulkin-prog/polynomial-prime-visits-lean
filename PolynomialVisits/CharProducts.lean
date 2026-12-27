module

public import PolynomialVisits.PoolNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Factorization and change of variables for countable characteristic functions -/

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

variable {Ω : I → Type*} {μ : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℝ}

theorem char_product (hμ : ∀ i, Weight (μ i)) (Y : ∀ i, Ω i → ℝ) :
    charValue (massProduct μ) (fun z ↦ ∑ i, Y i (z i)) =
      ∏ i, charValue (μ i) (Y i) := by
  let f (i : I) (z : Ω i) := (μ i z:ℂ) * wave (Y i z)
  have he := (weight_product hμ).char_hasSum (fun z ↦ ∑ i, Y i (z i))
  have hs : Tendsto (fun S : Finset (∀ i, Ω i) ↦ ∑ z ∈ S, ∏ i, f i (z i)) atTop
      (𝓝 (charValue (massProduct μ) (fun z ↦ ∑ i, Y i (z i)))) := by
    simpa only [massProduct,Complex.ofReal_prod,wave_product,←prod_mul_distrib,f]
      using! he
  let E (T : ∀ i, Finset (Ω i)) := Fintype.piFinset T
  have ht : Tendsto E atTop atTop := by
    refine tendsto_atTop.2 fun S ↦ ?_
    filter_upwards [eventually_ge_atTop (fun i ↦ S.image (fun z ↦ z i))] with T hT
    exact fun z hz ↦ Fintype.mem_piFinset.mpr fun i ↦ hT i (mem_image.mpr ⟨z,hz,rfl⟩)
  have hh (i : I) : Tendsto (fun T : ∀ i, Finset (Ω i) ↦ T i) atTop atTop := by
    refine tendsto_atTop.2 fun U ↦ ?_
    filter_upwards [eventually_ge_atTop (Function.update (fun j ↦ (∅ : Finset (Ω j))) i U)]
      with T hT
    simpa using hT i
  have hu := tendsto_finsetProd (f := fun i (T : ∀ i, Finset (Ω i)) ↦ ∑ z ∈ T i, f i z) univ
    (fun i _ ↦ (show Tendsto _ atTop (𝓝 (charValue (μ i) (Y i))) from
      (hμ i).char_hasSum _).comp (hh i))
  exact tendsto_nhds_unique (hs.comp ht) (hu.congr fun T ↦ prod_univ_sum T f)

theorem char_pull {α β : Type*} {ν : α → ℝ} {η : β → ℝ} (hw : Weight ν)
    (f : α → β) (g : β → ℝ) (he : total ν f = η) :
    charValue ν (fun x ↦ g (f x)) = charValue η g := by
  have hs := hw.char_hasSum (fun x ↦ g (f x))
  refine Eq.symm (HasSum.tsum_eq ?_)
  refine (hs.tsum_fiberwise f).congr_fun fun z ↦ ?_
  rw [_root_.tsum_subtype (f := fun x ↦ (ν x:ℂ) * wave (g (f x))),←he,total,Complex.ofReal_tsum,←tsum_mul_right]
  exact tsum_congr fun a ↦ by by_cases h : f a = z <;> simp [h,Set.indicator,Matching.block]

theorem active_character {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
    {m : ι → Bool} {θ : ι → ℝ} {R δ C : ℝ} {T : Finset ℕ}
    (H : RootLimit P C) (h : Inside L t m θ R δ)
    (hp : ∀ p ∈ T, p.Prime) (ha : ∀ p ∈ T, cutAt (exp L) t < (p:ℝ)) (ξ : ι → ℝ) :
    charValue (biasedLaw P s L t m θ T) (potential L t m ξ) = poolChar P s L t m θ T ξ := by
  have h₀ : potential (T := T) L t m ξ =
      fun z ↦ ∑ p : T, signal m p.val ξ (z p) := by
    funext z
    rw [potential_sum]
    exact sum_congr rfl fun p _ ↦ ite_eq_left (ha p p.2)
  rw [h₀,poolChar,←prod_attach T]
  exact char_product (μ := fun p : T ↦ localLaw P s L t m θ p.val)
    (fun p ↦ (h.site H (hp p p.2) s).1) (fun p ↦ signal m p.val ξ)

end Blocks

end
end
end PolynomialVisits
