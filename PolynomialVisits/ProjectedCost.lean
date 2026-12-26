module

public import PolynomialVisits.FiberLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square norms after projection, including the exceptional part -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X Y E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {p : X → ℝ} {a b f : X → ℂ} {φ : X → Y} {W K P C D : ℝ}

def lawCost (W : ℝ) (g : Y → ℂ) : ℝ :=
  (∑' y, ‖g y‖)^2 + W * ∑' y, ‖g y‖^2

theorem lawCost_nonneg (hw : 0 ≤ W) (g : Y → ℂ) : 0 ≤ lawCost W g :=
  add_nonneg (sq_nonneg _) (mul_nonneg hw (tsum_nonneg fun _ ↦ sq_nonneg _))

theorem summable_norm_sq (hf : Summable f) : Summable (fun x ↦ ‖f x‖^2) := by
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := (∑' x, ‖f x‖)^2) fun s ↦ ?_
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _)
      (hf.norm.sum_le_tsum s (fun _ _ ↦ norm_nonneg _)) 2)

theorem pushMass_good {M : ℝ} (hw : 0 ≤ W) (hp : ∀ x, 0 ≤ p x) (hz : ∀ x, p x = 0 → a x = 0)
    (hs : HasSum p M) (ha : Summable a)
    (he : Summable (fun x ↦ ‖a x‖^2 / p x))
    (hk : ∀ y, W * pushMass φ p y ≤ K) :
    (∑' y, ‖pushMass φ a y‖)^2 ≤ M * (∑' x, ‖a x‖^2 / p x) ∧
    W * (∑' y, ‖pushMass φ a y‖^2) ≤ K * ∑' x, ‖a x‖^2 / p x := by
  constructor
  · have h := mass_cs hp hz hs.summable ha he
    rw [hs.tsum_eq] at h
    exact (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
      (pushMass_l1 φ ha) 2).trans h
  have he' := pushMass_sum φ he
  rw [← tsum_mul_left, ← he'.tsum_eq, ← tsum_mul_left]
  refine ((summable_norm_sq (pushMass_sum φ ha).summable).mul_left W).tsum_le_tsum
    (fun y ↦ ?_) (he'.summable.mul_left K)
  refine (mul_le_mul_of_nonneg_left (pushMass_cs φ hp hz hs.summable ha he y) hw).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hk y)
    (pushMass_nonneg φ (fun x ↦ div_nonneg (sq_nonneg _) (hp x)) y)

/-- One mixed term controls the entire exceptional contribution. This
avoids any maximum-atom estimate on either summand separately. -/
theorem lawCost_split (he : ∀ x, f x = a x + b x) (ha : Summable a) (hb : Summable b)
    (hw : 0 ≤ W) (hP : ∀ x, W * ‖f x‖ ≤ P) :
    lawCost W f ≤ 2 * (∑' x, ‖a x‖)^2 + W * (∑' x, ‖a x‖^2) +
      (2 * (∑' x, ‖b x‖)^2 + 2 * P * ∑' x, ‖b x‖) := by
  have hf : Summable f := (ha.add hb).congr fun x ↦ (he x).symm
  have h (x) : ‖f x‖ ≤ ‖a x‖ + ‖b x‖ := he x ▸ norm_add_le (a x) (b x)
  have h1 : (∑' x, ‖f x‖)^2 ≤ 2 * (∑' x, ‖a x‖)^2 + 2 * (∑' x, ‖b x‖)^2 := by
    refine (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
      (hf.norm.tsum_le_tsum h (ha.norm.add hb.norm)) 2).trans ?_
    rw [ha.norm.tsum_add hb.norm]
    linarith [sq_nonneg ((∑' x, ‖a x‖) - (∑' x, ‖b x‖))]
  have h2 : W * (∑' x, ‖f x‖^2) ≤ W * (∑' x, ‖a x‖^2) + 2 * P * ∑' x, ‖b x‖ := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_norm_sq ha).mul_left W).tsum_add (hb.norm.mul_left (2 * P))]
    refine ((summable_norm_sq hf).mul_left W).tsum_le_tsum (fun x ↦ ?_)
      (((summable_norm_sq ha).mul_left W).add (hb.norm.mul_left (2 * P)))
    have hh : ‖f x‖^2 ≤ ‖a x‖^2 + 2 * ‖f x‖ * ‖b x‖ := by
      linarith [sq_nonneg (‖f x‖ - ‖a x‖), mul_le_mul_of_nonneg_left (h x) (norm_nonneg (f x))]
    linarith only [mul_le_mul_of_nonneg_left hh hw,
      mul_le_mul_of_nonneg_right (hP x) (norm_nonneg (b x))]
  unfold lawCost
  linarith only [h1,h2]

/-- The good part need only be controlled on the box supporting it.
No support condition on the bad part or on the projection. -/
theorem projected_split {T : Finset X} (hw : 0 ≤ W) (hP : 0 ≤ P)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (ht : ∀ x ∈ T, 0 < p x)
    (he : ∀ x, f x = a x + b x) (ha : ∀ x ∉ T, a x = 0) (hb : Summable b)
    (hk : ∀ y, W * pushMass φ p y ≤ K) (hr : ∀ y, W * ‖pushMass φ f y‖ ≤ P) :
    lawCost W (pushMass φ f) ≤ (2+K) * errorSq T p a +
      (2 * (∑' x, ‖b x‖)^2 + 2 * P * ∑' x, ‖b x‖) := by
  have ha' : Summable a := summable_of_ne_finset_zero ha
  have hz (x) (hx : p x = 0) : a x = 0 :=
    ha x (fun h ↦ (ht x h).ne' hx)
  have he' (x) (hx : x ∉ T) : ‖a x‖^2 / p x = 0 := by simp [ha x hx]
  have hg := pushMass_good hw hp hz hs ha' (summable_of_ne_finset_zero he') hk
  rw [one_mul,tsum_eq_sum he'] at hg
  have hf (y) : pushMass φ f y = pushMass φ a y + pushMass φ b y := by
    rw [funext he, pushMass_add φ ha' hb]
  refine (lawCost_split hf (pushMass_sum φ ha').summable
    (pushMass_sum φ hb).summable hw hr).trans (add_le_add ?_ ?_)
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hg.1 (by norm_num)) hg.2
  · have hh := pushMass_l1 φ hb
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hh 2) (by norm_num))
      (mul_le_mul_of_nonneg_left hh (by positivity))

theorem sum_from_sqrt {I : Type*} {J : Finset I} {a : I → ℝ}
    (ha : ∀ j ∈ J, 0 ≤ a j) (h : ∑ j ∈ J, √(a j) ≤ D) : ∑ j ∈ J, a j ≤ D^2 := by
  calc
    _ = ∑ j ∈ J, √(a j)^2 := sum_congr rfl fun j hj ↦ (sq_sqrt (ha j hj)).symm
    _ ≤ _ := (sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ sqrt_nonneg _)).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sqrt_nonneg _) h 2)

def projectionConstant (K P C D : ℝ) :=
  (2 + K) * C + (2 * (D^2)^2 + 2 * P * D^2)

theorem projected_cost {I : Type*} {J : Finset I} {T : I → Finset X}
    {a b f : I → X → ℂ} {p : I → X → ℝ} {W : I → ℝ} {φ : I → X → Y}
    (hw : ∀ j ∈ J, 0 ≤ W j) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hp : ∀ j ∈ J, ∀ x, 0 ≤ p j x) (hs : ∀ j ∈ J, HasSum (p j) 1)
    (ht : ∀ j ∈ J, ∀ x ∈ T j, 0 < p j x)
    (he : ∀ j ∈ J, ∀ x, f j x = a j x + b j x)
    (ha : ∀ j ∈ J, ∀ x ∉ T j, a j x = 0) (hb : ∀ j ∈ J, Summable (b j))
    (hk : ∀ j ∈ J, ∀ y, W j * pushMass (φ j) (p j) y ≤ K)
    (hr : ∀ j ∈ J, ∀ y, W j * ‖pushMass (φ j) (f j) y‖ ≤ P)
    (hc : ∑ j ∈ J, errorSq (T j) (p j) (a j) ≤ C)
    (hd : ∑ j ∈ J, √(∑' x, ‖b j x‖) ≤ D) :
    ∑ j ∈ J, lawCost (W j) (pushMass (φ j) (f j)) ≤ projectionConstant K P C D := by
  have h (j) (hj : j ∈ J) := projected_split (hw j hj) hP (hp j hj) (hs j hj) (ht j hj)
    (he j hj) (ha j hj) (hb j hj) (hk j hj) (hr j hj)
  have hb₀ (j) (_ : j ∈ J) : 0 ≤ ∑' x, ‖b j x‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  have hb₁ := sum_from_sqrt hb₀ hd
  have hb₂ := (sum_sq_le_sq_sum_of_nonneg hb₀).trans (pow_le_pow_left₀ (sum_nonneg hb₀) hb₁ 2)
  refine (sum_le_sum h).trans ?_
  simp only [projectionConstant, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left hb₂ (by norm_num))
      (mul_le_mul_of_nonneg_left hb₁ (by positivity)))

end
end
end PolynomialVisits
