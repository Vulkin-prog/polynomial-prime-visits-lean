module

public import PolynomialVisits.MovingGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Null sets for the records, switching thresholds and test functions -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}
variable {κ : Type*} {A : Finset ℝ} {a : ℝ} {p r s : ℝ → κ → ℝ}

theorem ae_skew (h : i ≠ j) (c : ℝ) :
    ∀ᵐ x : Fin q → ℝ ∂volume, x i ≠ c * x j := by
  let L : (Fin q → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i - c • LinearMap.proj j
  have hn : L ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (Pi.single i (1:ℝ))
    simp [L,h.symm] at hh
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule volume L.ker
    (mt LinearMap.ker_eq_top.mp hn))
  intro x hx
  change ¬x i ≠ c * x j at hx
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (not_not.mp hx))

structure Regular (A : Finset ℝ) (x : Fin q → ℝ) : Prop where
  inj : Function.Injective x
  skew : ∀ i j, i ≠ j → ∀ a ∈ A, x i ≠ 2*a*x j

theorem regular_ae (A : Finset ℝ) (q : ℕ) : ∀ᵐ x : Fin q → ℝ ∂volume, Regular A x := by
  have hi : ∀ᵐ x : Fin q → ℝ ∂volume, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases h : i = j
    · simp [h]
    · simpa [h] using ae_skew h 1
  have hs : ∀ᵐ x : Fin q → ℝ ∂volume, ∀ i j, i ≠ j → ∀ a : A, x i ≠ 2*(a:ℝ)*x j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases h : i = j
    · simp [h]
    · filter_upwards [ae_all_iff.mpr fun a : A ↦ ae_skew h (2*(a:ℝ))] with x hx
      exact fun _ ↦ hx
  filter_upwards [hi,hs] with x hx hy
  exact ⟨fun i j h ↦ by_contra fun hn ↦ hx i j hn h,
    fun i j h a ha ↦ hy i j h ⟨a,ha⟩⟩

theorem Regular.no_tie (h : Regular A x) (hx : x ∈ interior q) (p r : ℝ → κ → ℝ)
    (hr : ¬ IsRecord x i) : x i ≠ 2*separation A p r*summit x i := by
  rcases separation_cases A p r with hz | hm
  · rw [hz,mul_zero,zero_mul]; exact (mem_interior.mp hx i).1.ne'
  obtain ⟨j,_,hj⟩ := summit_at x i
  have hn : i ≠ j := by
    intro he; subst j; exact (below_summit h.inj hr).ne hj.symm
  rw [hj]
  exact h.skew i j hn _ hm.1

theorem summit_ae (q : ℕ) {P : ℝ → Prop} (hp : ∀ᵐ u : ℝ ∂volume, P u) :
    ∀ᵐ x : Fin q → ℝ ∂volume, ∀ i, P (summit x i) := by
  have hh : ∀ᵐ x : Fin q → ℝ ∂volume, ∀ i, P (x i) := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval _ i).ae hp
  filter_upwards [hh] with x hx i
  obtain ⟨j,_,he⟩ := summit_at x i
  rw [he]
  exact hx j

end Occupation

end
end
end PolynomialVisits
