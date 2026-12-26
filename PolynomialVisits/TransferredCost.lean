module

public import PolynomialVisits.CountLattice
public import PolynomialVisits.PoissonProjection
public import PolynomialVisits.EntropySplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Transferring the mixed bound to the corrected reference law -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {D L R H : ℝ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

omit [DecidableEq ι] [Fintype ι] in
theorem real_variation (hg : Summable g) (s : Finset (ι → ℕ)) :
    ∑ x ∈ s, |(g (asInt x)).re| ≤ ∑' x, ‖g x‖ := by
  classical
  refine (sum_le_sum (s := s) fun x _ ↦ Complex.abs_re_le_norm (g (asInt x))).trans ?_
  rw [← sum_image (f := fun x ↦ ‖g x‖) asInt_injective.injOn]
  exact hg.norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)

theorem real_cost (ht : ∀ i, 0 < (t i:ℝ)) (hu : ∀ i, 0 < (u i:ℝ))
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hc : ∀ i, (t i:ℝ) ≤ 2 * u i)
    (hr : 0 ≤ R) (hs : ∀ i, 4*R ≤ (t i:ℝ)) (hf : ∀ x ∉ box t R, f x = 0)
    (s : Finset (ι → ℕ)) :
    ∑ x ∈ s, (f (asInt x)).re ^ 2 / poissonWeight u x ≤
      comparisonFactor (Fintype.card ι) D * errorSq (box t R) (qMass t) f := by
  let T := s.filter (fun x ↦ asInt x ∈ box t R)
  have he : ∑ x ∈ s, (f (asInt x)).re ^ 2 / poissonWeight u x =
      ∑ x ∈ T, (f (asInt x)).re ^ 2 / poissonWeight u x := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro x h hx
    have hh : asInt x ∉ box t R := fun h' ↦ hx (mem_filter.mpr ⟨h,h'⟩)
    simp [hf _ hh]
  rw [he]
  have hsub : T.image asInt ⊆ box t R := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun x ↦ ‖f x‖^2 / qMass t x) hsub
    (fun x _ _ ↦ div_nonneg (sq_nonneg _) (qMass_nonneg _ _))
  rw [sum_image asInt_injective.injOn] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_pos (5 * D * Fintype.card ι)).le)
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hb := (box_band hr hs (mem_filter.mp hx).2).2
  rw [counts_asInt] at hb
  have hw := weight_comparison ht hu hd x (fun i ↦ by linarith [(hb i).2, hc i])
  rw [qMass_asInt]
  have hp := poissonWeight_pos ht x
  have hq := poissonWeight_pos hu x
  have hn := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f (asInt x))) 2
  rw [sq_abs] at hn
  rw [← mul_div_assoc, div_le_div_iff₀ hq hp, mul_right_comm, mul_comm _ (poissonWeight u x)]
  nlinarith [mul_le_mul hn hw hp.le (sq_nonneg _)]

def transferredPrice (d : ℕ) (D H A : ℝ) (j : ℕ) :=
  2 * (comparisonFactor d D * A + inversePrice d D H * (1 / (j:ℝ)^2))

theorem transferred_cost (ht : ∀ i, 0 < (t i:ℝ)) (hh : 0 < H) (hj : 0 < j)
    (hd : ∀ i, |(u i:ℝ) - t i| ≤ D) (hc : ∀ i, (t i:ℝ) ≤ 2 * u i)
    (hu : ∀ i, H*j ≤ (u i:ℝ))
    (hr : 0 ≤ R) (hs : ∀ i, 4*R ≤ (t i:ℝ)) (hf : ∀ x ∉ box t R, f x = 0)
    (s : Finset (ι → ℕ)) :
    ∑ x ∈ s, ((f (asInt x)).re - tangentError t u x)^2 / poissonWeight u x ≤
      transferredPrice (Fintype.card ι) D H (errorSq (box t R) (qMass t) f) j := by
  have hp (i : ι) : 0 < (u i:ℝ) := lt_of_lt_of_le (by positivity) (hu i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (real_cost ht hp hd hc hr hs hf s) (reverse_finite ht hh hj hd hu s))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((f (asInt x)).re +
    tangentError t u x)]) (poissonWeight_nonneg _ _)

end
end
end PolynomialVisits
