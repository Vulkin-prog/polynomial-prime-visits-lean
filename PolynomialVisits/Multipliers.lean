module

public import PolynomialVisits.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two differences as translated measures with controlled multipliers -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℝ≥0}
  {j : ℕ} {B δ L K M D W : ℝ} {x v : ι → ℤ}
  {Y : Type*} [AddCommGroup Y] {φ : (ι → ℤ) →+ Y}
  {p : (ι → ℤ) → ℝ} {l f a b : (ι → ℤ) → ℂ}

def localFactor (δ B : ℝ) := 1 + B/δ
def farFactor (δ B : ℝ) := (1 + (B+1)/δ) * (8/δ)^2 + 1/δ

def centralBox (t : ι → ℝ≥0) (δ : ℝ) (j : ℕ) := box t (δ*j/2/2)

/-- A multiplier acts at the source cell of the translation. -/
def difference (v : ι → ℤ) (l f : (ι → ℤ) → ℂ) (x : ι → ℤ) :=
  l (x-v) * f (x-v) - f x

structure Controlled (t : ι → ℝ≥0) (j : ℕ) (δ B : ℝ) (l : (ι → ℤ) → ℂ) : Prop where
  localBound : ∀ x ∈ box t (δ*j), ‖l x‖ ≤ localFactor δ B
  outer : ∀ x ∉ box t (δ*j/2/2/2), ‖l x‖ ≤ farFactor δ B * radiusSq t x / (j:ℝ)^2

theorem outer_one (hd : 0 < δ) (hj : 0 < (j:ℝ)) (hx : x ∉ box t (δ*j/2/2/2)) :
    1 ≤ (8/δ)^2 * (radiusSq t x / (j:ℝ)^2) := by
  rw [mem_box] at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hh := pow_le_pow_left₀ (by positivity) (le_of_not_ge hi) 2
  rw [sq_abs] at hh
  have hs := hh.trans (radiusSq_coord t x i)
  field_simp
  linarith

theorem controlled_one (t : ι → ℝ≥0) (hd : 0 < δ) (hb : 0 < B) (hj : 0 < (j:ℝ)) :
    Controlled t j δ B (fun _ ↦ 1) := by
  constructor
  · intro _ _
    rw [norm_one,localFactor]
    exact le_add_of_nonneg_right (by positivity)
  intro x hx
  rw [norm_one,farFactor,mul_div_assoc,add_mul,mul_assoc]
  have hr := radiusSq_nonneg t x
  exact (outer_one hd hj hx).trans ((le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))

def coordinate (i : ι) (s : ℝ) (x : ι → ℤ) : ℂ := ↑((x i:ℝ)/s)

theorem controlled_coordinate (hd : 0 < δ) (hb : 0 < B) (hj : 0 < (j:ℝ))
    {i : ι} {s : ℝ} (ht : (t i:ℝ) ≤ B*j) (hs : δ*j ≤ s) :
    Controlled t j δ B (coordinate i s) := by
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h (x : ι → ℤ) : |(x i:ℝ)| ≤ B*j + |(x i:ℝ) - t i| := by
    have hh := abs_add_le ((x i:ℝ)-t i) (t i)
    rw [sub_add_cancel,abs_of_nonneg (t i).coe_nonneg] at hh
    linarith
  constructor
  · intro x hx
    rw [coordinate,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs']
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hs).trans ?_
    rw [localFactor,div_le_iff₀ (by positivity), add_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ hd.ne']
    linarith [h x,mem_box.mp hx i]
  intro x hx
  have hh : |(x i:ℝ) - t i| * j ≤ (j:ℝ)^2 + radiusSq t x := by
    nlinarith [sq_nonneg (|(x i:ℝ) - t i| - j), radiusSq_coord t x i,sq_abs ((x i:ℝ)-t i)]
  have he : |(x i:ℝ)| / (δ*j) ≤ (B+1)/δ + (1/δ)*(radiusSq t x / (j:ℝ)^2) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right (h x) hj.le]
  rw [coordinate,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs']
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hs).trans (he.trans ?_)
  rw [farFactor,mul_div_assoc,add_mul,mul_assoc]
  exact add_le_add ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (outer_one hd hj hx))) le_rfl

omit [Fintype ι] in
theorem delta_difference (i : ι) (f : (ι → ℤ) → ℂ) :
    delta i f = difference (stepAt i) (fun _ ↦ 1) f := by
  funext x
  rw [difference,one_mul]
  rfl

omit [Fintype ι] in
theorem stein_difference (i : ι) (s : ℝ) (f : (ι → ℤ) → ℂ) :
    stein i s f = difference (-stepAt i) (coordinate i s) f := by
  funext x
  simp [stein,difference,coordinate,stepAt]

end
end
end PolynomialVisits
