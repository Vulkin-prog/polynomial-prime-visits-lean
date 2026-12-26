module

public import PolynomialVisits.MomentTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From scalar tests to uniform exponential bounds on the vector length -/

namespace PolynomialVisits.Matching
open Finset Filter
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {α β γ δ : Type*} {μ f : α → ℝ} {ν g : β → ℝ}
  {A : α → γ} {B : β → γ} {U : α → δ} {V : β → δ}
variable {K L C : ℝ} {F G : α → ℝ} {H : β → ℝ}

open Real

theorem Moment.const (hs : HasSum μ 1) (r : ℝ) : Moment μ (fun _ ↦ r) r :=
  ⟨(hs.mul_right r).summable, (hs.mul_right r).tsum_eq.le.trans (one_mul r).le⟩

theorem Moment.finite_sum {T : Finset β} {Z : β → α → ℝ} {D : β → ℝ}
    (hs : HasSum μ 1) (h : ∀ i ∈ T, Moment μ (Z i) (D i)) :
    Moment μ (fun a ↦ ∑ i ∈ T, Z i a) (∑ i ∈ T, D i) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using Moment.const hs 0
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

variable {ι : Type*} [Fintype ι] {θ : ℝ}

def euclid (v : ι → ℝ) := √(∑ i, (v i)^2)

theorem euclid_nonneg (v : ι → ℝ) : 0 ≤ euclid v := sqrt_nonneg _

theorem euclid_sq (v : ι → ℝ) : euclid v ^ 2 = ∑ i, (v i)^2 :=
  sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem euclid_le_max [Nonempty ι] (v : ι → ℝ) :
    ∃ i, euclid v ≤ ((Fintype.card ι:ℝ)+1) * |v i| := by
  obtain ⟨i,hi,h⟩ := exists_max_image univ (fun j ↦ |v j|) univ_nonempty
  refine ⟨i,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  have he := sum_le_sum (s := univ) (fun j hj ↦
    pow_le_pow_left₀ (abs_nonneg _) (h j hj) 2)
  simp only [sq_abs,sum_const,card_univ,nsmul_eq_mul] at he
  rw [mul_pow,sq_abs]
  exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) (sq_nonneg _))

theorem euclid_exp (v : ι → ℝ) (ht : 0 ≤ θ) :
    exp (θ / ((Fintype.card ι:ℝ) + 1) * euclid v) ≤ 1 + ∑ i, exp (θ * |v i|) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [euclid]
  | inr h =>
    obtain ⟨i,hi⟩ := euclid_le_max v
    refine le_add_of_nonneg_of_le zero_le_one ((exp_le_exp.mpr ?_).trans
      (single_le_sum (f := fun i ↦ exp (θ * |v i|)) (fun _ _ ↦ (exp_pos _).le) (mem_univ i)))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hi ht).trans_eq (by ring)

theorem Moment.euclidean {X : α → ι → ℝ} (hs : HasSum μ 1) (hp : ∀ a, 0 ≤ μ a)
    (ht : 0 ≤ θ) (h : ∀ i, Moment μ (fun a ↦ exp (θ * |X a i|)) K) :
    Moment μ (fun a ↦ exp (θ / ((Fintype.card ι:ℝ)+1) * euclid (X a))) (1+Fintype.card ι*K) := by
  have he := Moment.finite_sum (Z := fun i a ↦ exp (θ * |X a i|)) (T := univ)
    (D := fun _ ↦ K) hs (fun i _ ↦ h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact ((Moment.const hs 1).add he).mono (Weight.of_sum hp hs) (fun _ ↦ (exp_pos _).le)
    (fun a ↦ euclid_exp _ ht)

end
end
end PolynomialVisits.Matching
