module

public import PolynomialVisits.RegularGaps
public import PolynomialVisits.WordMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded nonnegative test functions on logarithmic time -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {ι : Type*} {H : ℝ} {h : ι → ℝ → ℝ} {q T : ℕ} {x : Fin q → ℝ}

/-- The continuity requirement is local to almost every point in (0,1).
Values at discontinuities, including both endpoints, are allowed to vary. -/
structure Probe (h : ι → ℝ → ℝ) (H : ℝ) : Prop where
  size : 0 ≤ H
  measurable : ∀ a, Measurable (h a)
  range : ∀ a, ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ h a u ∧ h a u ≤ H
  continuous : ∀ a, ∀ᵐ u : ℝ ∂volume, u ∈ Set.Ioo (0:ℝ) 1 → ContinuousAt (h a) u

def instant (T j : ℕ) := log (j:ℝ) / log (T:ℝ)

def readout (h : ι → ℝ → ℝ) (T : ℕ) (a : ι) (j : ℕ) := h a (instant T j)

theorem instant_mem {j : ℕ} (hj : j ∈ Icc 1 T) : instant T j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hp : (1:ℝ) ≤ j := by exact_mod_cast hl
  have hp' : (j:ℝ) ≤ T := by exact_mod_cast hu
  exact ⟨div_nonneg (log_nonneg hp) (log_nonneg (hp.trans hp')),
    div_le_one_of_le₀ (log_le_log (zero_lt_one.trans_le hp) hp') (log_nonneg (hp.trans hp'))⟩

theorem Probe.bounds (hh : Probe h H) (T : ℕ) :
    ∀ a, ∀ j ∈ Icc 1 T, 0 ≤ readout h T a j ∧ readout h T a j ≤ H :=
  fun a _ hj ↦ hh.range a _ (instant_mem hj)

theorem Probe.at_summit (hh : Probe h H) (b : Fin q → ι) :
    ∀ᵐ x : Fin q → ℝ ∂volume, x ∈ interior q → ∀ i, ContinuousAt (h (b i)) (summit x i) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ summit_ae q (hh.continuous (b i))] with x hx hxi i
  exact hx i i (summit_inside hxi i)

theorem probe_const (c : ι → ℝ) (hc : ∀ a, 0 ≤ c a ∧ c a ≤ H) (hh : 0 ≤ H) :
    Probe (fun a _ ↦ c a) H :=
  ⟨hh,fun _ ↦ measurable_const,fun a _ _ ↦ hc a,
    fun _ ↦ Eventually.of_forall fun _ _ ↦ continuousAt_const⟩

theorem probe_one (ι : Type*) : Probe (fun _ : ι ↦ fun _ ↦ 1) 1 :=
  probe_const _ (fun _ ↦ ⟨zero_le_one,le_rfl⟩) zero_le_one

theorem Probe.scale (hh : Probe h H) {c : ℝ} (hc : 0 ≤ c) :
    Probe (fun a u ↦ c * h a u) (c*H) :=
  ⟨mul_nonneg hc hh.size,fun a ↦ measurable_const.mul (hh.measurable a),
    fun a u hu ↦ ⟨mul_nonneg hc (hh.range a u hu).1,
      mul_le_mul_of_nonneg_left (hh.range a u hu).2 hc⟩,
    fun a ↦ (hh.continuous a).mono fun _ hu hi ↦ continuousAt_const.mul (hu hi)⟩

theorem Probe.add {k : ι → ℝ → ℝ} {B : ℝ} (hh : Probe h H) (hk : Probe k B) :
    Probe (fun a u ↦ h a u + k a u) (H+B) :=
  ⟨add_nonneg hh.size hk.size,fun a ↦ (hh.measurable a).add (hk.measurable a),
    fun a u hu ↦ ⟨add_nonneg (hh.range a u hu).1 (hk.range a u hu).1,
      add_le_add (hh.range a u hu).2 (hk.range a u hu).2⟩,
    fun a ↦ ((hh.continuous a).and (hk.continuous a)).mono fun _ hu hi ↦
      (hu.1 hi).add (hu.2 hi)⟩

end Occupation

end
end
end PolynomialVisits
