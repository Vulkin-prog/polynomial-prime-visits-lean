module

public import PolynomialVisits.Entropy
public import PolynomialVisits.PoissonComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Relative entropy and the Poisson law with matching means -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {t u : ι → ℝ≥0} {p : (ι → ℕ) → ℝ}

structure Matched (p : (ι → ℕ) → ℝ) (u : ι → ℝ≥0) : Prop extends MassOne p where
  moment : ∀ i, HasSum (fun x ↦ p x * (x i:ℝ)) (u i:ℝ)

theorem poisson_matched (u : ι → ℝ≥0) : Matched (poissonWeight u) u :=
  ⟨⟨poissonWeight_nonneg u, poissonWeight_hasSum u⟩, GridMean.coord u⟩

omit [Fintype ι] in
theorem Matched.no_mass (hp : Matched p u) {i : ι} (hi : (u i:ℝ) = 0)
    {x : ι → ℕ} (hx : 0 < p x) : x i = 0 := by
  have hh := hp.moment i
  have h := (hh.summable.le_tsum x fun y _ ↦ mul_nonneg (hp.nonneg y)
    (Nat.cast_nonneg _)).trans_eq (hh.tsum_eq.trans hi)
  by_contra he
  exact (not_lt.mpr h) (by positivity)

omit [Fintype ι] in
theorem Matched.supported (hp : Matched p u) {x : ι → ℕ} (hx : 0 < p x) (i : ι) :
    0 < mass (u i) (x i) := by
  rcases (u i).coe_nonneg.eq_or_lt with h|h
  · rw [hp.no_mass h.symm hx, h.symm]
    simp [mass]
  exact mass_pos h _

theorem Matched.dominated (hp : Matched p u) : Dominated p (poissonWeight u) :=
  fun _ hx ↦ prod_pos (fun i _ ↦ hp.supported hx i)

theorem log_ratio (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ)) {x : ι → ℕ} (hx : 0 < p x) :
    log (poissonWeight u x / poissonWeight t x) =
      ∑ i, ((t i:ℝ) - u i + (x i:ℝ) * log (u i / (t i:ℝ))) := by
  unfold poissonWeight
  rw [← prod_div_distrib, log_prod (fun i _ ↦ (div_pos (hp.supported hx i)
    (mass_pos (ht i) _)).ne')]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (u i).coe_nonneg.eq_or_lt with h|h
  · rw [hp.no_mass h.symm hx, h.symm]
    simp [mass, log_inv]
  exact log_mass_ratio h (ht i) _

theorem Matched.affine_sum (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ)) :
    HasSum (fun x ↦ p x * log (poissonWeight u x / poissonWeight t x))
      (∑ i, psi (u i) (t i)) := by
  let f (i : ι) (x : ι → ℕ) := p x * ((t i:ℝ) - u i + (x i:ℝ) * log (u i / (t i:ℝ)))
  have hh (i : ι) : HasSum (f i) (psi (u i) (t i)) := by
    have hc := (hp.total.mul_right ((t i:ℝ)-u i)).add
      ((hp.moment i).mul_right (log (u i / (t i:ℝ))))
    rw [show (1:ℝ) * ((t i:ℝ)-u i) + u i * log (u i / (t i:ℝ)) = psi (u i) (t i)
      by unfold psi; ring] at hc
    exact hc.congr_fun fun x ↦ by unfold f; ring
  refine (hasSum_sum (s := univ) (f := f) fun i _ ↦ hh i).congr_fun fun x ↦ ?_
  simp only [f, ← mul_sum]
  rcases (hp.nonneg x).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · rw [log_ratio hp ht h]

theorem poisson_KL (ht : ∀ i, 0 < (t i:ℝ)) (u : ι → ℝ≥0) :
    KL (poissonWeight u) (poissonWeight t) = ∑ i, psi (u i) (t i) :=
  ((poisson_matched u).affine_sum ht).tsum_eq

theorem Matched.project (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ))
    (hk : FiniteKL p (poissonWeight t)) :
    HasSum (fun x ↦ p x * log (p x / poissonWeight u x))
      (KL p (poissonWeight t) - KL (poissonWeight u) (poissonWeight t)) := by
  rw [poisson_KL ht]
  refine ((Summable.hasSum hk).sub (hp.affine_sum ht)).congr_fun fun x ↦ ?_
  rcases (hp.nonneg x).eq_or_lt with h|h
  · simp [← h]
  · have hu := hp.dominated x h
    have ht' := poissonWeight_pos ht x
    rw [log_div h.ne' hu.ne', log_div h.ne' ht'.ne', log_div hu.ne' ht'.ne']
    ring

/-- Equation (projectionkl) including the case of vanishing actual means.
The reference law on the left has strictly positive rates. -/
theorem Matched.projection_kl (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ))
    (hk : FiniteKL p (poissonWeight t)) :
    KL p (poissonWeight t) = KL p (poissonWeight u) + KL (poissonWeight u) (poissonWeight t) :=
  (sub_eq_iff_eq_add.mp (hp.project ht hk).tsum_eq.symm)

theorem Matched.minimal (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ))
    (hk : FiniteKL p (poissonWeight t)) :
    KL p (poissonWeight u) ≤ KL p (poissonWeight t) := by
  rw [hp.projection_kl ht hk, poisson_KL ht]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ psi_nonneg (u i).coe_nonneg (ht i))

theorem Matched.tv (hp : Matched p u) (ht : ∀ i, 0 < (t i:ℝ))
    (hk : FiniteKL p (poissonWeight t)) :
    TV p (poissonWeight u) ^ 2 ≤ KL p (poissonWeight u) :=
  tv_sq_le hp.toMassOne (poisson_matched u).toMassOne hp.dominated (hp.project ht hk).summable

end
end
end PolynomialVisits
