module

public import PolynomialVisits.ProjectLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected errors and tails with a finite second moment -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X Y E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {p : X → ℝ} {a b f : X → ℂ} {φ : X → Y} {W K P C D : ℝ}

theorem projected_domination {r : X → ℝ} {M : ℝ} (hw : 0 ≤ W) (hm : 0 ≤ M) (hK : 0 ≤ K)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p M) (hk : ∀ y, W * pushMass φ p y ≤ K)
    (hb : ∀ T : Finset X, ∑ x ∈ T, p x * (r x)^2 ≤ D)
    (hf : ∀ x, ‖f x‖ ≤ p x * r x) :
    Summable f ∧ lawCost W (pushMass φ f) ≤ (M+K)*D := by
  have hd := summable_of_sum_le (f := fun x ↦ p x * (r x)^2)
    (fun x ↦ mul_nonneg (hp x) (sq_nonneg _)) hb
  have hf' : Summable f := by
    refine Summable.of_norm_bounded (hs.summable.add hd) fun x ↦ (hf x).trans ?_
    have h : r x ≤ 1 + (r x)^2 := by linarith [sq_nonneg (r x - 1),sq_nonneg (r x)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h (hp x)
  have hz (x) (hx : p x = 0) : f x = 0 :=
    norm_le_zero_iff.mp (by simpa [hx] using hf x)
  have hu (x) : ‖f x‖^2 / p x ≤ p x * (r x)^2 := by
    rcases (hp x).eq_or_lt with h | h
    · simp [← h]
    rw [div_le_iff₀ h]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans_eq (by ring)
  have he := Summable.of_nonneg_of_le (fun x ↦ div_nonneg (sq_nonneg _) (hp x)) hu hd
  have hv := pushMass_good hw hp hz hs hf' he hk
  refine ⟨hf', (add_le_add hv.1 hv.2).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left ((he.tsum_le_tsum hu hd).trans
    (hd.tsum_le_of_sum_le hb)) (add_nonneg hm hK)

theorem lawCost_join (hw : 0 ≤ W) (hf : Summable f) (ha : Summable a)
    (hb : Summable b) (h : ∀ x, ‖f x‖ ≤ ‖a x‖ + ‖b x‖) :
    lawCost W f ≤ 2 * (lawCost W a + lawCost W b) := by
  have hu := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
    (hf.norm.tsum_le_tsum h (ha.norm.add hb.norm)) 2
  rw [ha.norm.tsum_add hb.norm] at hu
  have hh (x) : ‖f x‖^2 ≤ 2 * (‖a x‖^2 + ‖b x‖^2) := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (h x) 2,sq_nonneg (‖a x‖-‖b x‖)]
  have he := (summable_norm_sq hf).tsum_le_tsum hh
    (((summable_norm_sq ha).add (summable_norm_sq hb)).mul_left 2)
  rw [tsum_mul_left, (summable_norm_sq ha).tsum_add (summable_norm_sq hb)] at he
  unfold lawCost
  linarith only [hu,sq_nonneg ((∑' x, ‖a x‖) - (∑' x, ‖b x‖)),
    mul_le_mul_of_nonneg_left he hw]

theorem projected_add (φ : X → Y) (hw : 0 ≤ W) (ha : Summable a) (hb : Summable b) :
    lawCost W (pushMass φ (fun x ↦ a x + b x)) ≤
      2 * (lawCost W (pushMass φ a) + lawCost W (pushMass φ b)) := by
  apply lawCost_join hw (pushMass_sum φ (ha.add hb)).summable
    (pushMass_sum φ ha).summable (pushMass_sum φ hb).summable
  intro y
  rw [pushMass_add φ ha hb]
  exact norm_add_le _ _

theorem projected_sub (φ : X → Y) (hw : 0 ≤ W) (ha : Summable a) (hb : Summable b) :
    lawCost W (pushMass φ (fun x ↦ a x - b x)) ≤
      2 * (lawCost W (pushMass φ a) + lawCost W (pushMass φ b)) := by
  apply lawCost_join hw (pushMass_sum φ (ha.sub hb)).summable
    (pushMass_sum φ ha).summable (pushMass_sum φ hb).summable
  intro y
  rw [pushMass_sub φ ha hb]
  exact norm_sub_le _ _

theorem projected_translate [AddCommGroup X] [AddCommGroup Y] (φ : X →+ Y)
    (f : X → ℂ) (v : X) (W : ℝ) :
    lawCost W (pushMass φ (fun x ↦ f (x-v))) = lawCost W (pushMass φ f) := by
  have he : pushMass φ (fun x ↦ f (x-v)) = fun y ↦ pushMass φ f (y-φ v) :=
    funext (pushMass_translate φ v f)
  rw [he,lawCost,lawCost]
  exact congrArg₂ (· + ·)
    (congrArg (fun z : ℝ ↦ z^2) ((Equiv.subRight (φ v)).tsum_eq (fun y ↦ ‖pushMass φ f y‖)))
    (congrArg (fun z : ℝ ↦ W*z) ((Equiv.subRight (φ v)).tsum_eq (fun y ↦ ‖pushMass φ f y‖^2)))

end
end
end PolynomialVisits
