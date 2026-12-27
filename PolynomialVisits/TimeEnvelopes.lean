module

public import PolynomialVisits.MeasureReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous upper and lower approximations at the continuity points of a test -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped unitInterval NNReal Topology
variable {f : I → ℝ} {a : I} (hf : ∀ t, 0 ≤ f t)

def below (f : I → ℝ) (n : ℕ) (x : I) := ⨅ t : I, f t + n * dist t x

include hf in
theorem below_le (n : ℕ) (x t : I) : below f n x ≤ f t + n * dist t x := by
  refine ciInf_le ⟨0,?_⟩ t
  rintro _ ⟨b,rfl⟩
  exact add_nonneg (hf b) (by positivity)

include hf in
theorem below_self (n : ℕ) (x : I) : below f n x ≤ f x := by
  simpa using below_le hf n x x

theorem below_nonneg (n : ℕ) (x : I) (hf : ∀ t, 0 ≤ f t) : 0 ≤ below f n x :=
  le_ciInf fun t ↦ add_nonneg (hf t) (by positivity)

include hf in
theorem below_triangle (n : ℕ) (x y : I) : below f n x - n * dist x y ≤ below f n y := by
  refine le_ciInf fun t ↦ ?_
  have hd := mul_le_mul_of_nonneg_left (dist_triangle_right t x y) (Nat.cast_nonneg (α := ℝ) n)
  linarith [below_le hf n x t]

include hf in
theorem below_continuous (n : ℕ) : Continuous (below f n) := by
  refine (LipschitzWith.of_dist_le_mul (K := (n : ℝ≥0)) fun x y ↦ ?_).continuous
  rw [Real.dist_eq,abs_le,NNReal.coe_natCast]
  have h := below_triangle hf n y x
  rw [dist_comm y x] at h
  constructor <;> linarith [below_triangle hf n x y]

include hf in
theorem below_limit (h : ContinuousAt f a) : Tendsto (fun n ↦ below f n a) atTop (𝓝 (f a)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp h (ε/2) (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f a / δ))] with n hn
  have he : f a - ε/2 ≤ below f n a := by
    refine le_ciInf fun b ↦ ?_
    rcases lt_or_ge (dist b a) δ with hb | hb
    · have h' := (abs_lt.mp (Real.dist_eq (f b) (f a) ▸ hd hb)).1
      linarith [show 0 ≤ (n:ℝ) * dist b a by positivity]
    · have hh := (div_le_iff₀ hδ).mp hn
      linarith [hf b,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [below_self hf n a]

variable {ι : Type*} {h : ι → ℝ → ℝ} {H u : ℝ}

def Probe.lo (hh : Probe h H) (n : ℕ) (b : ι) : C(I,ℝ) :=
  ⟨below (fun t ↦ h b t) n,below_continuous (fun t ↦ (hh.range b t t.2).1) n⟩

def Probe.hi (hh : Probe h H) (n : ℕ) (b : ι) : C(I,ℝ) :=
  ⟨fun x ↦ H - below (fun t ↦ H - h b t) n x,continuous_const.sub
    (below_continuous (fun t ↦ sub_nonneg.mpr (hh.range b t t.2).2) n)⟩

theorem Probe.sandwich (hh : Probe h H) (n : ℕ) (b : ι) (x : I) :
    0 ≤ hh.lo n b x ∧ hh.lo n b x ≤ h b x ∧ h b x ≤ hh.hi n b x ∧ hh.hi n b x ≤ H := by
  have hn (t : I) := (hh.range b t t.2).1
  have hn' (t : I) := sub_nonneg.mpr (hh.range b t t.2).2
  exact ⟨below_nonneg n x hn,below_self hn n x,
    le_sub_comm.mpr (below_self hn' n x),sub_le_self _ (below_nonneg n x hn')⟩

theorem Probe.lo_range (hh : Probe h H) (n : ℕ) (a : ι) (x : I) :
    0 ≤ hh.lo n a x ∧ hh.lo n a x ≤ H :=
  ⟨(hh.sandwich n a x).1,(hh.sandwich n a x).2.1.trans (hh.range a x x.2).2⟩

theorem Probe.hi_range (hh : Probe h H) (n : ℕ) (a : ι) (x : I) :
    0 ≤ hh.hi n a x ∧ hh.hi n a x ≤ H :=
  ⟨(hh.range a x x.2).1.trans (hh.sandwich n a x).2.2.1,(hh.sandwich n a x).2.2.2⟩

theorem Probe.envelope_limit (hh : Probe h H) (b : ι)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hc : ContinuousAt (h b) u) :
    Tendsto (fun n ↦ extendTest (hh.lo n) b u) atTop (𝓝 (h b u)) ∧
    Tendsto (fun n ↦ extendTest (hh.hi n) b u) atTop (𝓝 (h b u)) := by
  let x := clamp u
  have hx : (x : ℝ) = u := clamp_mem (Set.Ioo_subset_Icc_self hu)
  have he : ContinuousAt (fun t : I ↦ h b t) x :=
    (show ContinuousAt (h b) x.val by rw [hx]; exact hc).comp continuous_subtypeVal.continuousAt
  have hl := below_limit (fun t ↦ (hh.range b t t.2).1) he
  have hh' := (tendsto_const_nhds (x := H)).sub (below_limit
    (fun t ↦ sub_nonneg.mpr (hh.range b t t.2).2) (continuousAt_const.sub he))
  simp only [sub_sub_cancel,hx] at hl hh'
  exact ⟨hl,hh'⟩

end Occupation

end
end
end PolynomialVisits
