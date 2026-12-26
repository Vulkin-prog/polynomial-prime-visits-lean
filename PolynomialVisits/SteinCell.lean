module

public import PolynomialVisits.WeightedProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cellwise relation between Stein and backward differences -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {R δ C D : ℝ} {a i : ι} {x w : ι → ℤ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

def stepAt (i : ι) : ι → ℤ := Pi.single i 1

@[simp] theorem step_length (i : ι) : length₁ (stepAt i) = 1 := by
  simp [stepAt, length₁, Pi.single_apply, apply_ite Int.natAbs]

theorem box_mono {S : ℝ} (h : S ≤ R) : box t S ⊆ box t R :=
  fun _ hx ↦ mem_box.mpr fun i ↦ (mem_box.mp hx i).trans h

theorem box_next (h : 2 ≤ R) (hx : x ∈ box t (R/2)) (i : ι) :
    x + stepAt i ∈ box t R :=
  box_add hx (by simp only [step_length, Nat.cast_one]; linarith)

theorem box_prev (h : 2 ≤ R) (hx : x ∈ box t (R/2)) (i : ι) :
    x - stepAt i ∈ box t R := by
  rw [sub_eq_add_neg]
  exact box_add hx (by simp only [length₁_neg,step_length, Nat.cast_one]; linarith)

/-- The Stein operator with a scalar reference parameter. -/
def stein (i : ι) (s : ℝ) (g : (ι → ℤ) → ℂ) (x : ι → ℤ) :=
  (((x i : ℝ) + 1) / s : ℝ) * g (x + stepAt i) - g x

def slope (t : ι → ℝ≥0) (i : ι) (x : ι → ℤ) : ℝ := (x i:ℝ) / t i - 1

def flux (t : ι → ℝ≥0) (i : ι) (f : (ι → ℤ) → ℂ) (x : ι → ℤ) :=
  slope t i x * (‖f x‖^2 / qMass t x)

theorem neighbor_ratio (hi : 0 < (t i:ℝ)) (hx : ∀ a, 0 ≤ x a) :
    qMass t (x - stepAt i) = qMass t x * ((x i:ℝ) / t i) := by
  obtain ⟨z,rfl⟩ := asInt_range x hx
  simpa only [stepAt,qMass_asInt,asInt,Int.cast_natCast] using shifted_asInt hi z

theorem neighbor_forward (hi : 0 < (t i:ℝ)) (hx : ∀ a, 0 ≤ x a) :
    qMass t x = qMass t (x + stepAt i) * (((x i:ℝ) + 1) / t i) := by
  have hn (a) : 0 ≤ (x + stepAt i) a := by
    refine add_nonneg (hx a) ?_
    by_cases h : a = i <;> simp [stepAt,h]
  have h := neighbor_ratio hi hn
  rw [add_sub_cancel_right] at h
  simpa only [Pi.add_apply, stepAt, Pi.single_eq_same, Int.cast_add,Int.cast_one] using h

theorem stein_quadratic (z w : ℂ) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : p = q * r) :
    ‖(r:ℂ) * w - z‖^2 / p = ‖z-w‖^2 / q +
      ((r-1) * (‖w‖^2 / q) - (r-1) * (‖z‖^2 / p)) := by
  have hr : r ≠ 0 := right_ne_zero_of_mul (he ▸ hp.ne')
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [he]
  field_simp
  ring

theorem slope_bound (hi : 0 < (t i:ℝ)) (hs : 4 * R ≤ (t i:ℝ))
    (hx : x ∈ box t R) : |slope t i x| ≤ 1 := by
  have hh := abs_le.mp (mem_box.mp hx i)
  unfold slope
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hi]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hi]
    linarith

theorem flux_bound (f : (ι → ℤ) → ℂ) (hi : 0 < (t i:ℝ))
    (hs : 4 * R ≤ (t i:ℝ)) (hx : x ∈ box t R) :
    |flux t i f x| ≤ ‖f x‖^2 / qMass t x := by
  have hn := div_nonneg (sq_nonneg ‖f x‖) (qMass_nonneg t x)
  rw [flux,abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn (slope_bound hi hs hx)

theorem stein_cell (i : ι) (f : (ι → ℤ) → ℂ) (ht : ∀ a, 0 < (t a:ℝ))
    (hs : ∀ a, 4 * R ≤ (t a:ℝ)) (h : 2 ≤ R) (hx : x ∈ box t (R/2)) :
    ‖stein i (t i) f x‖^2 / qMass t x ≤
      ‖delta i f (x + stepAt i)‖^2 / qMass t (x + stepAt i) +
        (flux t i f (x+stepAt i) - flux t i f x) := by
  have hx' := box_mono (by linarith : R/2 ≤ R) hx
  have hp := qMass_box ht hs x hx'
  have hq := qMass_box ht hs _ (box_next h hx i)
  have he := neighbor_forward (ht i) (fun a ↦ (box_pos ht hs hx' a).le)
  have hh : slope t i (x+stepAt i) = ((x i:ℝ)+1) / t i - 1 := by
    simp [slope, stepAt]
  have hle : slope t i x ≤ ((x i:ℝ)+1) / t i - 1 :=
    sub_le_sub (div_le_div_of_nonneg_right (by linarith) (ht i).le) le_rfl
  have hg : delta i f (x + stepAt i) = f x - f (x + stepAt i) := by
    unfold delta stepAt
    rw [add_sub_cancel_right]
  rw [stein, stein_quadratic _ _ hp hq he, hg, flux, flux, hh]
  exact add_le_add le_rfl (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hp.le)))

end
end
end PolynomialVisits
