module

public import PolynomialVisits.RecordGap
public import PolynomialVisits.PlanarScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Competing powers of a logarithmic gap and of the preceding time -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}

def ExponentialScale (f : ℕ → ℝ) (u : ℝ) :=
  Tendsto (fun T ↦ f T / exp (u * logSpan T)) atTop (𝓝 1)

variable {f g : ℕ → ℝ} {a : ℝ}

theorem ExponentialScale.pow (h : ExponentialScale f u) (hp : ∀ T, 0 ≤ f T) (a : ℝ) :
    ExponentialScale (fun T ↦ f T ^ a) (a * u) := by
  unfold ExponentialScale at *
  have he := h.rpow_const (p := a) (Or.inl one_ne_zero)
  rw [one_rpow] at he
  refine he.congr fun T ↦ ?_
  rw [div_rpow (hp T) (exp_pos _).le,← Real.exp_mul,show a * u * logSpan T =
    u * logSpan T * a by ring]

theorem ExponentialScale.small (hf : ExponentialScale f u) (hg : ExponentialScale g v)
    (huv : u < v) : Tendsto (fun T ↦ f T / g T) atTop (𝓝 0) := by
  unfold ExponentialScale at *
  have he := (hf.div hg one_ne_zero).mul (exp_separation huv)
  rw [mul_zero] at he
  refine he.congr fun T ↦ ?_
  rw [Pi.div_apply,div_div_div_comm,div_mul_cancel₀ _ (by positivity)]

theorem ExponentialScale.log_limit (h : ExponentialScale f u) :
    Tendsto (fun T ↦ log (f T) / log (T:ℝ)) atTop (𝓝 u) := by
  unfold ExponentialScale at h
  have he := ((h.log one_ne_zero).div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add (span_ratio.const_mul u)
  rw [zero_add,mul_one] at he
  refine he.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with T ht
  have hp : 0 < f T := (zero_mul _).symm.trans_lt ((lt_div_iff₀ (exp_pos _)).mp ht)
  simp only [Function.comp_apply,Real.log_div hp.ne' (exp_pos _).ne',Real.log_exp,sub_div,
    ← mul_div_assoc,sub_add_cancel]

theorem when_log (hx : x ∈ interior q) (hd : Function.Injective x) (i : Fin q) :
    Tendsto (fun T ↦ log (whenAt x i T:ℝ) / log (T:ℝ)) atTop (𝓝 (summit x i)) :=
  ExponentialScale.log_limit (when_asymp hx hd i)

theorem before_power (hx : x ∈ interior q) (hd : Function.Injective x) (hr : ¬IsRecord x i)
    (a : ℝ) : ExponentialScale (fun T ↦ (beforeAt x i T:ℝ) ^ a) (a * summit x i) := by
  have he := before_asymp hx hd i
  rw [ite_eq_right hr] at he
  exact ExponentialScale.pow he (fun T ↦ by positivity) a

theorem gap_sqrt (hx : x ∈ interior q) (i : Fin q) :
    ExponentialScale (fun T ↦ √(logGap T (x i):ℝ)) (1/2 * x i) := by
  simp only [sqrt_eq_rpow]
  exact ExponentialScale.pow (logGap_asymp (mem_interior.mp hx i).1) (fun T ↦ by positivity) _

theorem easy_switch (hx : x ∈ interior q) (hd : Function.Injective x) (hr : ¬IsRecord x i)
    (ha : 2*a*summit x i < x i) :
    Tendsto (fun T ↦ (beforeAt x i T:ℝ)^a / √(logGap T (x i):ℝ)) atTop (𝓝 0) :=
  (before_power hx hd hr a).small (gap_sqrt hx i) (by linarith)

theorem hard_switch (hx : x ∈ interior q) (hd : Function.Injective x) (hr : ¬IsRecord x i)
    (ha : x i < 2*a*summit x i) :
    Tendsto (fun T ↦ √(logGap T (x i):ℝ) / (beforeAt x i T:ℝ)^a) atTop (𝓝 0) :=
  (gap_sqrt hx i).small (before_power hx hd hr a) (by linarith)

end Occupation

end
end
end PolynomialVisits
