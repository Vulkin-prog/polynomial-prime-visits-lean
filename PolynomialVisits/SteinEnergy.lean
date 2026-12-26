module

public import PolynomialVisits.SteinCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-box summation by parts for the forward estimate -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t u : ι → ℝ≥0}
  {R δ C D : ℝ} {a i : ι} {x w : ι → ℤ} {j : ℕ} {f g : (ι → ℤ) → ℂ}

omit [DecidableEq ι] in
theorem qError_nonneg (T : Finset (ι → ℤ)) (t : ι → ℝ≥0) (f : (ι → ℤ) → ℂ) :
    0 ≤ errorSq T (qMass t) f :=
  sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (qMass_nonneg _ _)

omit [DecidableEq ι] in
theorem qError_mono {T S : Finset (ι → ℤ)} (h : T ⊆ S) :
    errorSq T (qMass t) f ≤ errorSq S (qMass t) f :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ div_nonneg (sq_nonneg _) (qMass_nonneg _ _)

theorem flux_difference {T S : Finset (ι → ℤ)} (i : ι) (f : (ι → ℤ) → ℂ)
    (hi : 0 < (t i:ℝ)) (hs : 4 * R ≤ (t i:ℝ)) (hu : T ⊆ box t R) (hu' : S ⊆ T) :
    |∑ x ∈ T, flux t i f x - ∑ x ∈ S, flux t i f x| ≤
      errorSq (box t R \ S) (qMass t) f := by
  rw [← sum_sdiff_eq_sub hu']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun x hx ↦ flux_bound f hi hs (hu (Finset.mem_sdiff.mp hx).1))).trans ?_
  exact qError_mono (T := T \ S) fun x hx ↦
    Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩

/-- On any band of half the original radius, estimate the forward Stein
operator by the ordinary backward difference and an annular error.
There is no polynomial expansion and no degree cutoff in the proof. -/
theorem stein_energy (i : ι) (f : (ι → ℤ) → ℂ) (ht : ∀ a, 0 < (t a:ℝ))
    (hs : ∀ a, 4 * R ≤ (t a:ℝ)) (h : 4 ≤ R) :
    errorSq (box t (R/2)) (qMass t) (stein i (t i) f) ≤
      errorSq (box t R) (qMass t) (delta i f) +
      2 * errorSq (box t R \ box t (R/2/2)) (qMass t) f := by
  let T := box t (R/2)
  let S := box t (R/2/2)
  let v := fun x ↦ x + stepAt i
  have hv : Function.Injective v := fun _ _ h ↦ add_right_cancel h
  have ht₁ : T ⊆ box t R := box_mono (by linarith)
  have ht₂ : S ⊆ T := box_mono (by linarith)
  have hu₁ : T.image v ⊆ box t R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact box_next (by linarith) hy i
  have hu₂ : S ⊆ T.image v := by
    intro x hx
    exact mem_image.mpr ⟨x - stepAt i, box_prev (by linarith) hx i, sub_add_cancel _ _⟩
  have hh := sum_le_sum (s := T) fun x hx ↦ stein_cell i f ht hs (by linarith) hx
  rw [sum_add_distrib, sum_sub_distrib,
    ← sum_image (f := fun x ↦ ‖delta i f x‖^2 / qMass t x) hv.injOn,
    ← sum_image (f := flux t i f) hv.injOn] at hh
  refine hh.trans (add_le_add (qError_mono hu₁) ?_)
  have ha := (abs_le.mp (flux_difference i f (ht i) (hs i) ht₁ ht₂)).1
  have hb := (abs_le.mp (flux_difference i f (ht i) (hs i) hu₁ hu₂)).2
  unfold S at *
  linarith only [ha,hb]

omit [Fintype ι] in
theorem stein_parameters {s : ℝ} (i : ι) (f : (ι → ℤ) → ℂ) (hi : 0 < (t i:ℝ)) (h : s ≠ 0) :
    stein i s f = fun x ↦ (((t i:ℝ) / s : ℝ) : ℂ) * stein i (t i) f x +
      ((((t i:ℝ) - s) / s : ℝ) : ℂ) * f x := by
  funext x
  unfold stein
  push_cast
  have h₁ : ((t i:ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  have h₂ : (s:ℂ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

theorem qError_delta (i : ι) (f : (ι → ℤ) → ℂ) (ht : ∀ a, 0 < (t a:ℝ))
    (hs : ∀ a, 4 * R ≤ (t a:ℝ)) (h : 2 ≤ R) :
    errorSq (box t (R/2)) (qMass t) (delta i f) ≤
      6 * errorSq (box t R) (qMass t) f := by
  let v (x : ι → ℤ) := x - stepAt i
  have hv : Function.Injective v := fun _ _ h ↦ sub_left_inj.mp h
  have hu : (box t (R/2)).image v ⊆ box t R := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact box_prev h hy i
  have ht₁ := box_mono (t := t) (show R/2 ≤ R by linarith)
  have he : errorSq (box t (R/2)) (qMass t) (fun x ↦ f (v x)) ≤
      2 * errorSq (box t R) (qMass t) f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (qError_mono (t := t) (f := f) hu) (by norm_num))
    rw [errorSq,errorSq,sum_image hv.injOn,mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    have hp := qMass_box ht hs x (ht₁ hx)
    have hq := qMass_box ht hs _ (box_prev h hx i)
    have hratio : (x i:ℝ)/t i ≤ 2 := by
      have hh := (abs_le.mp (slope_bound (ht i) (hs i) (ht₁ hx))).2
      unfold slope at hh
      linarith
    have hh : qMass t (v x) ≤ 2 * qMass t x := by
      rw [show v x = x - stepAt i from rfl, neighbor_ratio (ht i)
        (fun a ↦ (box_pos ht hs (ht₁ hx) a).le), mul_comm 2]
      exact mul_le_mul_of_nonneg_left hratio hp.le
    rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  refine (errorSq_sub (T := box t (R/2)) (fun x _ ↦ qMass_nonneg t x)
    (fun x ↦ f (v x)) f).trans ?_
  linarith only [he,qError_mono (t := t) (f := f) ht₁]

end
end
end PolynomialVisits
