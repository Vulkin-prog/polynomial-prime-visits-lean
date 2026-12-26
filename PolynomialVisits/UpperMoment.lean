module

public import PolynomialVisits.PrimeIntervals
public import PolynomialVisits.EventBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential moment for sums of maximal valuations -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]

def height {T : Finset ℕ} (a : T → ι → ℕ) := ∑ p : T, (high (a p):ℝ)

theorem height_nonneg (a : T → ι → ℕ) : 0 ≤ height a :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem RootLimit.sub_event (H : RootLimit P C) (hp : ∀ p ∈ W, p.Prime)
    (h : T ⊆ W) (s : ι → ℤ) (F : (T → ι → ℕ) → Prop) :
    prob (distribution P s W) (fun a ↦ F (project h a)) = prob (distribution P s T) F := by
  rw [(H.weight hp s).map_event (project h) F,funext (H.project_list hp h s)]

theorem RootLimit.sum_exp (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime)
    (s : ι → ℤ) (ht : 0 ≤ t) (hx : ∀ p ∈ T, exp t / p ≤ 3/4)
    (V : Finset (T → ι → ℕ)) :
    ∑ a ∈ V, distribution P s T a * exp (t * height a) ≤
      exp (4*C * (exp t-1) * (∑ p ∈ T, (p:ℝ)⁻¹)) := by
  let f (p : T) (u : ι → ℕ) := exactMass P s p u * exp t ^ high u
  have hf (p : T) (u) : 0 ≤ f p u :=
    mul_nonneg (exact_nonneg (hp _ p.2) P s u) (by positivity)
  have he (a : T → ι → ℕ) : distribution P s T a * exp (t*height a) = ∏ p : T, f p (a p) := by
    rw [height,mul_sum,exp_sum,distribution,←prod_mul_distrib]
    refine prod_congr rfl fun p _ ↦ ?_
    dsimp only [f]
    rw [mul_comm t,exp_natCast_mul]
  simp_rw [he]
  refine (finite_mass_le hf V).trans ((prod_le_prod₀
    (fun p _ ↦ sum_nonneg fun u _ ↦ hf p u)
    (fun p _ ↦ H.exact_exp (hp _ p.2) s _ (one_le_exp_iff.mpr ht) (hx _ p.2))).trans_eq ?_)
  rw [←exp_sum,←sum_attach T (fun p ↦ (p:ℝ)⁻¹),mul_sum]
  simp_rw [div_eq_mul_inv]
  rfl

theorem small_ratio (hp : p.Prime) (hb : 2*t ≤ log p) : exp t / p ≤ 3/4 := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hq : (exp t)^2 ≤ p := by
    rw [sq,←exp_add,←le_log_iff_exp_le hp₀]
    linarith
  rw [div_le_iff₀ hp₀]
  nlinarith [mul_le_mul_of_nonneg_right h₂ hp₀.le]

def above (L M B u : ℝ) := observed L M B \ band L M u

theorem mem_above (hp : p ∈ above L M B u₀) :
    p.Prime ∧ exp (L/u₀) < p ∧ (p:ℝ) ≤ exp (L*B) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hc,hd,he⟩ := mem_observed.mp ha
  exact ⟨hc,lt_of_not_ge (fun h ↦ hb (mem_band.mpr ⟨hc,hd,h⟩)),he⟩

theorem upper_price (h : Regime C c L u₀) (hb : 1 ≤ B)
    (hg : (64*C*(8*B+12))^2 ≤ u₀) :
    4*C * (exp (log (2+u₀)/4)-1) * (∑ p ∈ above L M B u₀, (p:ℝ)⁻¹) ≤
      u₀/8 * log (2+u₀) := by
  have hu := h.pos
  have hc := h.constant
  have hB := zero_lt_one.trans_le hb
  have hl := zero_lt_one.trans_le h.weight
  have ht : 1 ≤ exp (log (2+u₀)/4) := one_le_exp_iff.mpr (by positivity)
  have he : exp (log (2+u₀)/4) ≤ √(2+u₀) := by
    apply le_sqrt_of_sq_le
    rw [sq,←exp_add,←le_log_iff_exp_le (by positivity)]
    linarith
  have hi := le_sqrt_of_sq_le hg
  have ha : √(2+u₀) ≤ 2*√u₀ := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2+u₀),sq_sqrt hu.le,sqrt_nonneg u₀,h.size]
  have hw : 4*C * (exp (log (2+u₀)/4)-1) * (8*B+12) ≤ u₀/8 := by
    have hh := mul_le_mul hi (by linarith : exp (log (2+u₀)/4)-1 ≤ 2*√u₀)
      (by linarith) (sqrt_nonneg _)
    linarith [sq_sqrt hu.le]
  exact (mul_le_mul_of_nonneg_left (reciprocal_upper h hb (fun _ hp ↦ mem_above hp))
    (mul_nonneg (by positivity) (sub_nonneg.mpr ht))).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hw hl.le)

theorem RootLimit.above_tail (H : RootLimit P C) (h : Regime C c L u₀)
    (hb : 1 ≤ B) (hg : (64*C*(8*B+12))^2 ≤ u₀) (s : ι → ℤ) :
    prob (distribution P s (above L M B u₀)) (fun a ↦ u₀ < height a) ≤
      loss (1/8) u₀ := by
  let t := log (2+u₀)/4
  have ht : 0 < t := by unfold t; linarith [h.weight]
  have hu := h.pos
  have hp : ∀ p ∈ above L M B u₀, p.Prime := fun _ h ↦ (mem_above h).1
  have hx (p) (hh : p ∈ above L M B u₀) : exp t / p ≤ 3/4 := by
    refine small_ratio (hp p hh) (le_trans ?_ ((lt_log_iff_exp_lt
      (Nat.cast_pos.mpr (hp p hh).pos)).mpr (mem_above hh).2.1).le)
    rw [le_div_iff₀ hu]
    unfold t
    linarith [h.range]
  refine ((H.weight hp s).exponential (H.sum_exp hp s ht.le hx) (b := t*u₀)
    (fun _ ha ↦ mul_le_mul_of_nonneg_left (le_of_lt ha) ht.le)).trans
    (exp_le_exp.mpr ?_)
  unfold t
  linarith [upper_price (M := M) h hb hg]

end
end
end PolynomialVisits.Valuations
