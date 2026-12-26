module

public import PolynomialVisits.PoissonBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A projected square-error estimate directly from relative entropy -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {X Y E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {p : X → ℝ} {a b f : X → ℂ} {φ : X → Y} {W K P C D : ℝ}

def gap (p q : X → ℝ) (x : X) := ((p x - q x:ℝ):ℂ)

theorem gap_summable {q : X → ℝ} (hp : MassOne p) (hq : MassOne q) :
    Summable (gap p q) :=
  summable_norm_iff.mp ((hp.total.summable.sub hq.total.summable).norm.congr
    fun x ↦ (Complex.norm_real (p x - q x)).symm)

theorem gap_cell {q : X → ℝ} (hp : MassOne p) (hq : MassOne q)
    (hd : Dominated p q) (x : X) :
    ‖gap p q x‖^2 / (p x + q x) ≤ 2 * psi (p x) (q x) := by
  rcases (add_nonneg (hp.nonneg x) (hq.nonneg x)).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact mul_nonneg (by norm_num) (hd.psi hp hq _)
  rw [gap,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_le_iff₀ h]
  have he : p x - q x = (√(p x) - √(q x)) * (√(p x) + √(q x)) := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt (hp.nonneg _),sq_sqrt (hq.nonneg _)]
  rw [he,mul_pow]
  have hv : (√(p x)+√(q x))^2 ≤ 2*(p x+q x) := by
    nlinarith [sq_sqrt (hp.nonneg x),sq_sqrt (hq.nonneg x),sq_nonneg (√(p x)-√(q x))]
  exact (mul_le_mul (hd.root hp hq _) hv (sq_nonneg _) (hd.psi hp hq _)).trans_eq (by ring)

/-- Use the sum of the two laws as denominator. No projection of
logarithms is required, including at a zero of a reference mean. -/
theorem projected_kl {q : X → ℝ} (hp : MassOne p) (hq : MassOne q) (hd : Dominated p q)
    (he : FiniteKL p q) (hw : 0 ≤ W) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hk : ∀ y, W * pushMass φ q y ≤ K) (hu : ∀ y, W * pushMass φ p y ≤ P) :
    lawCost W (pushMass φ (gap p q)) ≤ (2+P+K) * 2 * KL p q := by
  let r (x) := p x + q x
  have hr (x) : 0 ≤ r x := add_nonneg (hp.nonneg _) (hq.nonneg _)
  have hs : HasSum r 2 := by
    rw [show (2:ℝ)=1+1 by norm_num]
    exact hp.total.add hq.total
  have hz (x) (hx : r x = 0) : gap p q x = 0 := by
    unfold r at hx
    rw [gap,show p x - q x = 0 by linarith [hp.nonneg x,hq.nonneg x], Complex.ofReal_zero]
  have hi (y) : W * pushMass φ r y ≤ P+K := by
    unfold r
    rw [pushMass_add _ hp.total.summable hq.total.summable,mul_add]
    exact add_le_add (hu y) (hk y)
  have hv := (hp.psi_series hq he).mul_left 2
  have ha := Summable.of_nonneg_of_le (fun x ↦ div_nonneg (sq_nonneg ‖gap p q x‖) (hr x))
    (gap_cell hp hq hd) hv.summable
  have hq' := pushMass_good hw hr hz hs (gap_summable hp hq) ha hi
  refine (add_le_add hq'.1 hq'.2).trans ?_
  rw [← add_mul,← add_assoc, mul_assoc (2+P+K)]
  exact mul_le_mul_of_nonneg_left ((ha.tsum_le_tsum (gap_cell hp hq hd)
    hv.summable).trans_eq hv.tsum_eq) (by positivity)

theorem cost_single (hf : Summable f) (hw : 0 ≤ W) (x : X) :
    W * ‖f x‖^2 ≤ lawCost W f :=
  (mul_le_mul_of_nonneg_left ((summable_norm_sq hf).le_tsum x (fun _ _ ↦ sq_nonneg _))
    hw).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem pushMass_gap {q : X → ℝ} (hp : MassOne p) (hq : MassOne q)
    (φ : X → Y) (y : Y) :
    pushMass φ (gap p q) y = ((pushMass φ p y - pushMass φ q y:ℝ):ℂ) := by
  rw [← pushMass_sub _ hp.total.summable hq.total.summable,pushMass,pushMass,Complex.ofReal_tsum]
  rfl

end
end
end PolynomialVisits
