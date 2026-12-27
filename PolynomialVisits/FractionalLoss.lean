module

public import PolynomialVisits.TiltLoss
public import PolynomialVisits.TailWeights
public import PolynomialVisits.EventWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring exponential moments with any positive margin -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Matching Relative
variable {q c u d w a t : ℝ}

def savingRate (q : ℝ) := (q-1)/(q+1)

def share (q : ℝ) := (q-1)/(2*q)

def tiltFactor (q c : ℝ) := 1 + 1/(share q * c)

theorem savingRate_pos (hq : 1 < q) : 0 < savingRate q :=
  div_pos (by linarith) (by linarith)

theorem savingRate_le (hq : 1 < q) : savingRate q ≤ 1 :=
  (div_le_one (by linarith : 0 < q+1)).mpr (by linarith)

theorem share_pos (hq : 1 < q) : 0 < share q := div_pos (by linarith) (by linarith)

theorem tiltFactor_pos (hq : 1 < q) (hc : 0 < c) : 0 < tiltFactor q c := by
  have := share_pos hq
  unfold tiltFactor
  positivity

theorem fractional_case (hq : 1 < q) (a w d : ℝ) :
    a + share q * d ≤ w ∨
    a + share q * d ≤ -(savingRate q * w) + max (q * a) d := by
  have hq₀ := zero_lt_one.trans hq
  have hq₁ : 0 < q+1 := by linarith
  by_cases hh : a + share q * d ≤ w
  · exact Or.inl hh
  right
  have h₁ : (1+savingRate q) * (a + share q * d) ≤ max (q*a) d := by
    calc
      _ = 2/(q+1) * (q*a) + savingRate q * d := by
        unfold share savingRate
        field_simp
        ring
      _ ≤ 2/(q+1) * max (q*a) d + savingRate q * max (q*a) d :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (savingRate_pos hq).le)
      _ = max (q*a) d := by
        rw [←add_mul,show 2/(q+1) + savingRate q = 1 from by
          unfold savingRate; field_simp; ring,one_mul]
  linarith only [h₁,mul_le_mul_of_nonneg_left (le_of_not_ge hh) (savingRate_pos hq).le]

theorem fractional_pointwise (hq : 1 < q) (hc : 0 < c) (hd : 0 ≤ d) (a w : ℝ) :
    (1+d) * exp a ≤ tiltFactor q c *
      (exp (-(savingRate q * w)) * (exp (q*a) + exp (c*d)) + exp w) := by
  have hs := mul_pos (share_pos hq) hc
  have ht := add_one_le_exp (share q * c * d)
  have he : 1+d ≤ tiltFactor q c * exp (share q * c * d) := by
    have hu : d ≤ 1/(share q*c) * exp (share q*c*d) := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hs]
      linarith
    have h₀ : 0 ≤ share q*c*d := mul_nonneg hs.le hd
    rw [tiltFactor,add_mul,one_mul]
    linarith
  refine (mul_le_mul_of_nonneg_right he (exp_pos a).le).trans ?_
  rw [mul_assoc,←exp_add,mul_assoc,add_comm _ a]
  apply mul_le_mul_of_nonneg_left _ (tiltFactor_pos hq hc).le
  rcases fractional_case hq a w (c*d) with h|h
  · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left (by positivity))
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_add]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos w).le
  rcases le_total (q*a) (c*d) with h₁|h₁
  · rw [max_eq_right h₁]; exact le_add_of_nonneg_left (exp_pos _).le
  rw [max_eq_left h₁]
  exact le_add_of_nonneg_right (exp_pos _).le

def shiftedFee (q c A K E w : ℝ) :=
  tiltFactor q c * (exp (-(savingRate q * w)) * (A+K) + exp w * E)

variable {α : Type*} {μ F X : α → ℝ} {K A E : ℝ}

theorem fractional_moment (hμ : Weight μ) (hq : 1 < q) (hc : 0 < c)
    (hX : ∀ z, 0 ≤ X z) (hF : Moment μ (fun z ↦ exp (q * F z)) A)
    (hK : Moment μ (fun z ↦ exp (c * X z)) K)
    (P : α → Prop) (hE : prob μ P ≤ E) (w : ℝ) :
    Moment μ (part (fun z ↦ (1+X z) * exp (F z)) P) (shiftedFee q c A K E w) := by
  have ht := tiltFactor_pos hq hc
  refine finite_moment hμ (fun z ↦ by
    have := hX z
    unfold part
    split <;> positivity) fun S ↦ ?_
  let H := exp (-(savingRate q * w))
  have hH : 0 < H := exp_pos _
  calc
    _ ≤ ∑ z ∈ S, tiltFactor q c * (H * (μ z * exp (q * F z) + μ z * exp (c * X z))
        + exp w * part μ P z) := by
      refine sum_le_sum fun z _ ↦ ?_
      have hm := hμ.pos z
      by_cases hz : P z
      · simp only [part,ite_eq_left hz]
        exact (mul_le_mul_of_nonneg_left (fractional_pointwise hq hc (hX z) (F z) w)
          hm).trans (by unfold H; exact le_of_eq (by ring))
      simp only [part,ite_eq_right hz,mul_zero,add_zero]
      positivity
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        ((hF.1.sum_le_tsum S (fun z _ ↦ mul_nonneg (hμ.pos z) (exp_pos _).le)).trans hF.2)
        ((hK.1.sum_le_tsum S (fun z _ ↦ mul_nonneg (hμ.pos z) (exp_pos _).le)).trans hK.2))
        hH.le) (mul_le_mul_of_nonneg_left
          (((hμ.part P).sum.sum_le_tsum S (fun z _ ↦ (hμ.part P).pos z)).trans hE)
            (exp_pos _).le)) ht.le

def fractionalFee (n : ℕ) (q c A K E r : ℝ) :=
  tiltFactor q c * (1+|K|+|E|) * chargeCost n (savingRate q * r) |A|

def fractionalRate (q r : ℝ) := savingRate q * r / 4

variable {r x : ℝ}

theorem fractionalRate_pos (hq : 1 < q) (hr : 0 < r) : 0 < fractionalRate q r :=
  div_pos (mul_pos (savingRate_pos hq) hr) (by norm_num)

theorem fractionalRate_le (hq : 1 < q) (hr : 0 < r) : fractionalRate q r ≤ r := by
  unfold fractionalRate
  linarith [mul_le_mul_of_nonneg_right (savingRate_le hq) hr.le]

theorem fractionalFee_nonneg (hq : 1 < q) (hc : 0 < c) (hr : 0 < r)
    (n : ℕ) (A K E : ℝ) : 0 ≤ fractionalFee n q c A K E r :=
  mul_nonneg (mul_nonneg (tiltFactor_pos hq hc).le (by positivity))
    (chargeCost_nonneg (mul_pos (savingRate_pos hq) hr) ..)

theorem fractional_budget (hq : 1 < q) (hc : 0 < c) (hr : 0 < r)
    (ht : 1 ≤ t) (hx : 0 ≤ x) (hxt : x ≤ t^2)
    (n : ℕ) (A K E : ℝ) :
    √t ^ n * shiftedFee q c (exp (A*t)) K (E * loss (4*r) (t^2))
        (r*t^2*log (2+t^2)) ≤ fractionalFee n q c A K E r * loss (fractionalRate q r) x := by
  have ht₀ := zero_le_one.trans ht
  have ht₂ : t ≤ t^2 := by nlinarith
  have ht₁ := ht.trans ht₂
  let f := exp (|A| * t^2)
  have hf : 1 ≤ f := one_le_exp_iff.mpr (by positivity)
  have hf₀ := zero_le_one.trans hf
  let b := savingRate q * r
  have hb : 0 < b := mul_pos (savingRate_pos hq) hr
  have hl : 0 < loss b (t^2) := exp_pos _
  have h₁ : exp (A*t) + K ≤ (1+|K|)*f := by
    rw [add_mul,one_mul]
    exact add_le_add (exp_le_exp.mpr (mul_le_mul (le_abs_self A) ht₂ ht₀ (abs_nonneg _)))
      ((le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _) hf))
  have h₂ : exp (r*t^2*log (2+t^2)) * (E * loss (4*r) (t^2)) ≤ |E| * f * loss b (t^2) := by
    rw [mul_left_comm,show exp (r*t^2*log (2+t^2)) * loss (4*r) (t^2) = loss (3*r) (t^2)
        from by unfold loss; rw [←exp_add]; congr 1; ring]
    have he : b ≤ 3*r := by
      unfold b
      linarith [mul_le_mul_of_nonneg_right (savingRate_le hq) hr.le]
    exact mul_le_mul ((le_abs_self E).trans (le_mul_of_one_le_right (abs_nonneg E) hf))
      (loss_anti_rate ht₁ he) (exp_pos _).le (by positivity)
  have h₃ : shiftedFee q c (exp (A*t)) K (E * loss (4*r) (t^2)) (r*t^2*log (2+t^2)) ≤
      tiltFactor q c * (1+|K|+|E|) * f * loss b (t^2) := by
    rw [shiftedFee,show exp (-(savingRate q * (r*t^2*log (2+t^2)))) = loss b (t^2)
        by unfold loss b; congr 1; ring]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hl.le) h₂)
      (tiltFactor_pos hq hc).le).trans (by exact le_of_eq (by ring))
  have he := charge_loss hb (abs_nonneg A) hx hxt n
  have h₄ : √t ≤ 2*t^2+1 := by nlinarith [sq_sqrt ht₀, sqrt_nonneg t]
  have h₅ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
    (remainderRate_pos (half_pos hb)).le (sq_nonneg t)))
  have hz : 0 ≤ tiltFactor q c * (1+|K|+|E|) :=
    mul_nonneg (tiltFactor_pos hq hc).le (by positivity)
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ √t ^ n)).trans ?_
  calc
    _ = tiltFactor q c * (1+|K|+|E|) * (f * (√t ^ n * loss b (t^2))) := by ring
    _ ≤ _ := by
      rw [fractionalFee,mul_assoc _ (chargeCost ..)]
      apply mul_le_mul_of_nonneg_left _ hz
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) h₄ n) hl.le) hf₀).trans
          (he.trans (mul_le_of_le_one_right
            (mul_nonneg (chargeCost_nonneg hb ..) (exp_pos _).le) h₅))

end Valuations

end
end
end PolynomialVisits
