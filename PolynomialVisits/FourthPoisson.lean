module

public import PolynomialVisits.Fourth
public import PolynomialVisits.ProjectLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact central moments up to order four, with vanishing parameters allowed -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {u : ι → ℝ≥0} {j B : ℝ}

namespace GridMean

def z (u : ι → ℝ≥0) (i : ι) (x : ι → ℕ) := (x i:ℝ) - u i

theorem central_one (u : ι → ℝ≥0) (i : ι) : GridMean u (z u i) 0 :=
  ((coord u i).sub (const u (u i:ℝ))).congr (fun _ ↦ rfl) (by ring)

theorem central_step [DecidableEq ι] {i : ι} {f : (ι → ℕ) → ℝ} {a b : ℝ}
    (hf : GridMean u f a) (hg : GridMean u (fun x ↦ f (bump i x)) b) :
    GridMean u (fun x ↦ z u i x * f x) ((u i:ℝ) * (b-a)) :=
  ((size_bias (f := f) i hg).sub (hf.mul (u i:ℝ))).congr
    (by intro x; unfold z; ring) (by ring)

theorem central_two (u : ι → ℝ≥0) (i : ι) :
    GridMean u (fun x ↦ z u i x ^ 2) (u i:ℝ) := by
  classical
  have h := central_one u i
  have h' : GridMean u (fun x ↦ z u i (bump i x)) 1 :=
    (h.add (const u 1)).congr (by intro x; simp [z]; ring) (by ring)
  exact (central_step h h').congr (fun _ ↦ by ring) (by ring)

theorem central_three (u : ι → ℝ≥0) (i : ι) :
    GridMean u (fun x ↦ z u i x ^ 3) (u i:ℝ) := by
  classical
  have h := central_two u i
  have h' : GridMean u (fun x ↦ z u i (bump i x) ^ 2) ((u i:ℝ)+1) :=
    ((h.add ((central_one u i).mul 2)).add (const u 1)).congr
      (by intro x; simp [z]; ring) (by ring)
  exact (central_step (i := i) h h').congr (fun _ ↦ by ring) (by ring)

theorem central_four (u : ι → ℝ≥0) (i : ι) :
    GridMean u (fun x ↦ z u i x ^ 4) ((u i:ℝ) + 3 * (u i:ℝ)^2) := by
  classical
  have h := central_three u i
  have h' : GridMean u (fun x ↦ z u i (bump i x) ^ 3) (4*(u i:ℝ)+1) :=
    (((h.add ((central_two u i).mul 3)).add ((central_one u i).mul 3)).add (const u 1)).congr
      (by intro x; simp [z]; ring) (by ring)
  exact (central_step (i := i) h h').congr (fun _ ↦ by ring) (by ring)

end GridMean

def fourthPoissonPrice (d : ℕ) (B : ℝ) := d * (d * (B + 3*B^2))

theorem poisson_fourth (hj : 1 ≤ j) (hb : 0 ≤ B) (hu : ∀ i, (u i:ℝ) ≤ B*j) :
    Fourth (poissonWeight u) (fun i ↦ u i) j (fourthPoissonPrice (Fintype.card ι) B) := by
  intro s
  have h (x) : distanceSq (fun i ↦ u i) x ^ 2 ≤
      Fintype.card ι * ∑ i, GridMean.z u i x ^ 4 := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ))
      (fun i ↦ GridMean.z u i x ^ 2)
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ← pow_mul, show 2*2=4 from rfl,GridMean.z, distanceSq] using hh
  have hq (i) (_ : i ∈ (univ : Finset ι)) :
      ∑ x ∈ s, poissonWeight u x * GridMean.z u i x ^ 4 ≤ (B+3*B^2)*j^2 := by
    have hh := GridMean.central_four u i
    unfold GridMean at hh
    refine (hh.summable.sum_le_tsum s (fun x _ ↦
      mul_nonneg (poissonWeight_nonneg _ _) (by positivity))).trans (hh.tsum_eq.le.trans ?_)
    have hl := pow_le_pow_left₀ (u i).coe_nonneg (hu i) 2
    have hj' : j ≤ j^2 := by nlinarith
    linarith only [hu i,hl,mul_le_mul_of_nonneg_left hj' hb]
  refine (sum_le_sum (s := s) fun x _ ↦ mul_le_mul_of_nonneg_left (h x)
    (poissonWeight_nonneg _ _)).trans ?_
  have he (x : ι → ℕ) : poissonWeight u x * (Fintype.card ι * ∑ i, GridMean.z u i x ^ 4) =
      Fintype.card ι * ∑ i, poissonWeight u x * GridMean.z u i x ^ 4 := by
    rw [← mul_sum, mul_left_comm]
  simp_rw [he]
  rw [← mul_sum, sum_comm]
  have hv := sum_le_sum hq
  rw [sum_const,card_univ,nsmul_eq_mul] at hv
  refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans_eq ?_
  unfold fourthPoissonPrice
  ring

end
end
end PolynomialVisits
