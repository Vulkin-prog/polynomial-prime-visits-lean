module

public import PolynomialVisits.ProductDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A concentration inequality with local mass upper bounds and two distinguished outcomes -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Matrix
variable {Ω ι κ β : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ} {c t R : ℝ} {y : κ → ℝ}

variable [Fintype β] {W : β → Ω → ℝ} {Z : β → Ω → κ → ℤ}
  {D : β → ℝ} {f : β → ι → ℝ} {a : Ω} {b : ι → Ω}

structure Spread (φ : (ι → ℤ) →+ (κ → ℤ)) (W : β → Ω → ℝ) (Z : β → Ω → κ → ℤ)
    (D : β → ℝ) (f : β → ι → ℝ) (a : Ω) (b : ι → Ω) : Prop where
  positive : ∀ p u, 0 ≤ W p u
  cost : ∀ p, 0 ≤ D p
  upper : ∀ p, ∀ T : Finset Ω, ∑ u ∈ T, W p u ≤ D p
  gain : ∀ p i, 0 ≤ f p i
  pair : ∀ p i, 0 < f p i → b i ≠ a ∧ Z p a = 0 ∧ Z p (b i) = φ (stepAt i) ∧
    2 * f p i * D p ≤ W p a ∧ 2 * f p i * D p ≤ W p (b i)

variable (H : Spread φ W Z D f a b)
include H

omit [DecidableEq κ] [Fintype ι] [Fintype β] in
theorem Spread.local_decay (p : β) (i : ι) (V : Finset Ω) (hV : a ∈ V)
    (hb : b i ∈ V) (y : κ → ℝ) :
    ‖finiteTransform V (W p) (Z p) y‖ ≤ D p * exp (-(f p i * (1-cos (angle φ y i)))) := by
  rcases (H.gain p i).eq_or_lt with he|he
  · rw [←he,zero_mul,neg_zero,exp_zero,mul_one]
    exact (finite_trivial (fun u _ ↦ H.positive p u) _ _).trans (H.upper p _)
  obtain ⟨hd,h₀,h₁,ha,hb'⟩ := H.pair p i he
  rw [angle,←h₁]
  exact pair_decay (fun u _ ↦ H.positive p u) (H.upper p V) hV hb hd h₀ he.le ha hb' y

theorem Spread.product_decay (hl : Lifts φ l) (hc : 0 < c) (ht : 0 < t)
    (hf : ∀ i, c*t ≤ ∑ p, f p i) (V : β → Finset Ω)
    (ha : ∀ p, a ∈ V p) (hb : ∀ p i, b i ∈ V p) (y : κ → ℝ) (hy : ‖y‖ ≤ π) :
    ‖finiteTransform (Fintype.piFinset V) (arrayWeight W) (arrayImage Z) y‖ ≤
      (∏ p, D p) * exp (-(slopeDecay l c*t*‖y‖^2)) := by
  rw [factor_transform,norm_prod]
  refine hl.damping hy hc ht (prod_nonneg fun _ _ ↦ norm_nonneg _)
    (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦
      (finite_trivial (fun u _ ↦ H.positive p u) _ _).trans (H.upper p _))) ?_
  intro i
  have he := prod_le_prod₀ (s := univ) (fun _ _ ↦ norm_nonneg _)
    (fun p _ ↦ H.local_decay p i (V p) (ha p) (hb p i) y)
  rw [prod_mul_distrib,←exp_sum,sum_neg_distrib,←sum_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (hf i) (sub_nonneg.mpr (cos_le_one _)))))
    (prod_nonneg fun p _ ↦ H.cost p))

theorem Spread.peak (hl : Lifts φ l) (hc : 0 < c) (ht : 0 < t)
    (hf : ∀ i, c*t ≤ ∑ p, f p i) (S : Finset (β → Ω)) (k : κ → ℤ) :
    √t ^ Fintype.card κ * finiteAtom S (arrayWeight W) (arrayImage Z) k ≤
      (∏ p, D p) * smoothing κ (slopeDecay l c) := by
  let V (p : β) := insert a (univ.image b ∪ S.image (fun z ↦ z p))
  have hs : S ⊆ Fintype.piFinset V := fun x hx ↦ Fintype.mem_piFinset.mpr fun p ↦
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx))
  have hb (p i) : b i ∈ V p := mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem _ (mem_univ _)))
  refine le_trans ?_ (finite_peak (slopeDecay_pos l hc) ht (prod_nonneg fun p _ ↦ H.cost p)
    (H.product_decay hl hc ht hf V (fun _ ↦ mem_insert_self ..) hb) k)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ by
    split
    · exact prod_nonneg fun p _ ↦ H.positive p _
    · exact le_rfl)) (by positivity)

end
end
end PolynomialVisits
