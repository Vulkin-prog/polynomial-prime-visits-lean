module

public import PolynomialVisits.OccupationBound
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact integral representations of sums over gaps -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {q d i j T : ℕ} {g : Fin q → ℕ} {x : Fin q → ℝ}
    {f : (Fin q → ℕ) → ℝ} {a : ℕ → ℝ → ℕ} {b c : ℕ → ℝ} {C : ℝ}

/-- A quadrature for the atom scale. The change of variable is discrete and exact,
with a bounded correction converging to one at large gaps. -/
structure Mesh (d : ℕ) (a : ℕ → ℝ → ℕ) (b c : ℕ → ℝ) : Prop where
  meas : ∀ T, Measurable (a T)
  support : ∀ ⦃T⦄, 0 < T → ∀ ⦃u⦄, a T u ∈ Icc 1 T → |u| ≤ 1
  mass : ∀ ⦃T⦄, 0 < T → ∀ j ∈ Icc 1 T,
    c j * volume.real (a T ⁻¹' {j}) = (1 / atomScale d j) / b T
  bounded : ∀ ⦃j⦄, 0 < j → |c j| ≤ 2
  limit : Tendsto c atTop (𝓝 1)

def box (q : ℕ) : Set (Fin q → ℝ) := Set.Icc (-1) 1

theorem mem_box : x ∈ box q ↔ ∀ i, |x i| ≤ 1 := by
  simp only [box,Set.mem_Icc,Pi.le_def,Pi.neg_apply,Pi.one_apply,abs_le,forall_and]

def sumOnGaps (d T : ℕ) (f : (Fin q → ℕ) → ℝ) :=
  ∑ g ∈ simplex q T, f g * ∏ i, (1 / atomScale d (g i))

def cell (a : ℕ → ℝ → ℕ) (T : ℕ) (g : Fin q → ℕ) : Set (Fin q → ℝ) :=
  Set.univ.pi (fun i ↦ a T ⁻¹' {g i})

theorem mem_cell : x ∈ cell a T g ↔ a T ∘ x = g := by
  simp [cell,funext_iff]

def sampled (a : ℕ → ℝ → ℕ) (c : ℕ → ℝ) (T : ℕ) (f : (Fin q → ℕ) → ℝ)
    (x : Fin q → ℝ) :=
  if a T ∘ x ∈ simplex q T then f (a T ∘ x) * ∏ i, c (a T (x i)) else 0

theorem sampled_eq (a : ℕ → ℝ → ℕ) (c : ℕ → ℝ) (T : ℕ) (f : (Fin q → ℕ) → ℝ)
    (x : Fin q → ℝ) :
    sampled a c T f x = ∑ g ∈ simplex q T, (f g * ∏ i, c (g i)) *
      (cell a T g).indicator (1 : (Fin q → ℝ) → ℝ) x := by
  by_cases h : a T ∘ x ∈ simplex q T
  · rw [sum_eq_single_of_mem (a T ∘ x) h,Set.indicator_of_mem (mem_cell.mpr rfl),
      Pi.one_apply,mul_one,sampled,ite_eq_left h]
    · rfl
    · intro g _ hg
      rw [Set.indicator_of_notMem (mt mem_cell.mp (Ne.symm hg)),mul_zero]
  · rw [sampled,ite_eq_right h]
    symm
    refine sum_eq_zero fun g hg ↦ ?_
    have he : x ∉ cell a T g := fun hx ↦ h (by rw [mem_cell.mp hx]; exact hg)
    rw [Set.indicator_of_notMem he,mul_zero]

variable (H : Mesh d a b c)
include H

theorem Mesh.meas_cell (T : ℕ) (g : Fin q → ℕ) : MeasurableSet (cell a T g) :=
  MeasurableSet.univ_pi fun _ ↦ H.meas T (measurableSet_singleton _)

theorem Mesh.sub_box (ht : 0 < T) (hg : g ∈ simplex q T) : cell a T g ⊆ box q := by
  intro x hx
  have he := mem_cell.mp hx
  rw [← he] at hg
  exact mem_box.mpr fun i ↦ H.support ht (mem_tuples.mp (mem_filter.mp hg).1 i)

theorem Mesh.cell_integrable (ht : 0 < T) (hg : g ∈ simplex q T) :
    Integrable ((cell a T g).indicator (1 : (Fin q → ℝ) → ℝ)) volume := by
  apply IntegrableOn.integrable_indicator _ (H.meas_cell T g)
  exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set (H.sub_box ht hg)

theorem Mesh.cell_mass (ht : 0 < T) (hg : g ∈ simplex q T) :
    (∏ i, c (g i)) * volume.real (cell a T g) =
      (∏ i, 1 / atomScale d (g i)) / (b T)^q := by
  rw [measureReal_def,cell,volume_pi_pi,ENNReal.toReal_prod,← prod_mul_distrib]
  calc
    _ = ∏ i, (1 / atomScale d (g i)) / b T := prod_congr rfl fun i _ ↦
      H.mass ht (g i) (mem_tuples.mp (mem_filter.mp hg).1 i)
    _ = _ := by rw [prod_div_distrib]; simp

theorem Mesh.integral (ht : 0 < T) (f : (Fin q → ℕ) → ℝ) :
    (∫ x, sampled a c T f x) = sumOnGaps d T f / (b T)^q := by
  simp_rw [sampled_eq]
  rw [integral_finsetSum _ (fun g hg ↦ (H.cell_integrable ht hg).const_mul _),
    sumOnGaps,sum_div]
  refine sum_congr rfl fun g hg ↦ ?_
  rw [integral_const_mul,integral_indicator_one (H.meas_cell _ _),mul_assoc,
    H.cell_mass ht hg,mul_div_assoc]

theorem Mesh.sampled_integrable (ht : 0 < T) (f : (Fin q → ℕ) → ℝ) :
    Integrable (sampled a c T f) volume := by
  rw [funext (sampled_eq a c T f)]
  exact integrable_finsetSum _ fun g hg ↦ (H.cell_integrable ht hg).const_mul _

theorem Mesh.sampled_bound (ht : 0 < T) (hC : 0 ≤ C)
    (hf : ∀ g ∈ simplex q T, |f g| ≤ C) (x : Fin q → ℝ) :
    ‖sampled a c T f x‖ ≤ (box q).indicator (fun _ ↦ C * 2^q) x := by
  rw [sampled]
  split
  next hg =>
    rw [Set.indicator_of_mem (H.sub_box ht hg (mem_cell.mpr rfl)),
      Real.norm_eq_abs,abs_mul,Finset.abs_prod]
    refine mul_le_mul (hf _ hg) ?_ (prod_nonneg fun _ _ ↦ abs_nonneg _) hC
    simpa using prod_le_prod₀ (s := (univ : Finset (Fin q)))
      (fun i _ ↦ abs_nonneg (c (a T (x i))))
      (fun i _ ↦ H.bounded ((mem_simplex.mp hg).1 i))
  next =>
    rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

variable {α : Type*} {l : Filter α} {n : α → ℕ} {F : α → (Fin q → ℕ) → ℝ}

theorem Mesh.sum_limit [l.IsCountablyGenerated] (hn : Tendsto n l atTop)
    (hC : 0 ≤ C) (hf : ∀ᶠ z in l, ∀ g ∈ simplex q (n z), |F z g| ≤ C)
    {G : (Fin q → ℝ) → ℝ} (h : ∀ᵐ x ∂volume,
      Tendsto (fun z ↦ sampled a c (n z) (F z) x) l (𝓝 (G x))) :
    Tendsto (fun z ↦ sumOnGaps d (n z) (F z) / (b (n z))^q) l (𝓝 (∫ x, G x)) := by
  have ht := hn.eventually (eventually_gt_atTop 0)
  have he := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun z ↦ sampled a c (n z) (F z))
    ((box q).indicator (fun _ ↦ C * 2^q))
    (ht.mono fun z hz ↦ (H.sampled_integrable hz _).aestronglyMeasurable)
    ((ht.and hf).mono fun _ hz ↦ Eventually.of_forall (H.sampled_bound hz.1 hC hz.2))
    (IntegrableOn.integrable_indicator (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      measurableSet_Icc) h
  exact he.congr' (ht.mono fun z hz ↦ H.integral hz _)

theorem Mesh.inside_limit (hn : Tendsto n l atTop)
    (hg : ∀ᶠ z in l, a (n z) ∘ x ∈ simplex q (n z))
    (hx : ∀ i, Tendsto (fun T ↦ a T (x i)) atTop atTop)
    {y : ℝ} (hf : Tendsto (fun z ↦ F z (a (n z) ∘ x)) l (𝓝 y)) :
    Tendsto (fun z ↦ sampled a c (n z) (F z) x) l (𝓝 y) := by
  have he : Tendsto (fun z ↦ ∏ i, c (a (n z) (x i))) l (𝓝 (∏ _i : Fin q, (1:ℝ))) :=
    tendsto_finsetProd _ fun i _ ↦ H.limit.comp ((hx i).comp hn)
  simp only [prod_const_one] at he
  have ht := hf.mul he
  rw [mul_one] at ht
  exact ht.congr' (hg.mono fun _ hz ↦ (ite_eq_left hz).symm)

end Occupation

end
end
end PolynomialVisits
