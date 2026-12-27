module

public import PolynomialVisits.TimeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Record weights and the limiting moments for arbitrary tests -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {ι : Type*} {H : ℝ} {h : ι → ℝ → ℝ} {q T : ℕ} {x : Fin q → ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ}
    {A : Finset ℝ} {p : ι → ℝ → κ → ℝ}

def shapes (V : Matrix κ κ ℝ) (p : ι → ℝ → κ → ℝ) (a : ι) := rho V (p a (1/2))

def overlap (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) (a b : ι) :=
  1 - 2*separation A (p b) (p a)

def gateAt (c : ι → ℝ) (D : ι → ι → ℝ) (b : Fin q → ι) (x : Fin q → ℝ) (i : Fin q) :=
  if IsRecord x i then c (b i)
  else if (1-D (previous b i) (b i)) * summit x i < x i then (1:ℝ) else 0

def factor (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ)
    (b : Fin q → ι) (x : Fin q → ℝ) (i : Fin q) :=
  h (b i) (summit x i) * gateAt c D b x i

def recordWeight (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ)
    (b : Fin q → ι) (x : Fin q → ℝ) :=
  ∏ i, factor c D h b x i

theorem gate_eq (V : Matrix κ κ ℝ) (A : Finset ℝ) (p : ι → ℝ → κ → ℝ) (b : Fin q → ι)
    (x : Fin q → ℝ) (i : Fin q) :
    gate V A (p (b i)) (p (previous b i)) x i =
    gateAt (shapes V p) (overlap A p) b x i := by
  simp only [gate,gateAt,shapes,overlap,sub_sub_cancel]

theorem shapes_bound (hv : V.PosDef) (p : ι → ℝ → κ → ℝ) (a : ι) :
    0 ≤ shapes V p a ∧ shapes V p a ≤ 1 :=
  ⟨(rho_pos ..).le,rho_le hv _⟩

omit [Fintype κ] [DecidableEq κ] in
theorem overlap_bound (hA : Powers A) (p : ι → ℝ → κ → ℝ) (a b : ι) :
    0 ≤ overlap A p a b ∧ overlap A p a b ≤ 1 := by
  unfold overlap
  constructor <;> linarith [hA.separation_le (p b) (p a),separation_nonneg A (p b) (p a)]

theorem factor_measurable (c : ι → ℝ) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) (i : Fin q) : Measurable fun x ↦ factor c D h b x i := by
  refine ((hh.measurable _).comp (measurable_summit i)).mul ?_
  exact Measurable.ite (measurable_record i) measurable_const (Measurable.ite
    (measurableSet_lt (measurable_const.mul (measurable_summit i)) (measurable_pi_apply i))
    measurable_const measurable_const)

theorem weight_measurable (c : ι → ℝ) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) : Measurable (recordWeight c D h b) :=
  Finset.measurable_fun_prod _ fun i _ ↦ factor_measurable c D hh b i

theorem factor_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) (hx : x ∈ interior q) (i : Fin q) :
    0 ≤ factor c D h b x i ∧ factor c D h b x i ≤ H := by
  have he := hh.range (b i) _ (Set.Ioo_subset_Icc_self (summit_inside hx i))
  have hg : 0 ≤ gateAt c D b x i ∧ gateAt c D b x i ≤ 1 := by
    unfold gateAt
    split
    · exact hc _
    · split <;> simp
  exact ⟨mul_nonneg he.1 hg.1,(mul_le_of_le_one_right he.1 hg.2).trans he.2⟩

theorem weight_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) (hx : x ∈ interior q) : ‖recordWeight c D h b x‖ ≤ H^q := by
  have he := factor_bound hc D hh b hx
  rw [recordWeight,Real.norm_of_nonneg (prod_nonneg fun i _ ↦ (he i).1)]
  simpa using prod_le_prod₀ (s := (univ : Finset (Fin q)))
    (fun i _ ↦ (he i).1) (fun i _ ↦ (he i).2)

theorem interior_lt_top (q : ℕ) : volume (interior q) < ⊤ := by
  rw [interior,volume_pi_pi]
  simp [Real.volume_Ioo]

theorem weight_integrable (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (b : Fin q → ι) : IntegrableOn (recordWeight c D h b) (interior q) :=
  IntegrableOn.of_bound (interior_lt_top q) (weight_measurable c D hh b).aestronglyMeasurable
    (H^q) ((ae_restrict_mem (measurable_interior q)).mono fun _ hx ↦ weight_bound hc D hh b hx)

variable [Fintype ι]

def recordCoeff (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (q : ℕ) :=
  ∑ b : Fin q → ι, ∫ x in interior q, recordWeight c D h b x

def recordMoment (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) (q : ℕ) :=
  (q.factorial:ℝ) * recordCoeff c D h q

theorem coeff_bound (hc : ∀ a, 0 ≤ c a ∧ c a ≤ 1) (D : ι → ι → ℝ) (hh : Probe h H)
    (q : ℕ) : ‖recordCoeff c D h q‖ ≤ (Fintype.card ι * H)^q := by
  have he (b : Fin q → ι) :
      ‖∫ x in interior q, recordWeight c D h b x‖ ≤ H^q := by
    simpa [interiorVolume,content] using norm_setIntegral_le_of_norm_le_const
      (f := recordWeight c D h b) (interior_lt_top q) (fun _ hx ↦ weight_bound hc D hh b hx)
  refine (norm_sum_le ..).trans ?_
  simpa [Fintype.card_fun,mul_pow] using sum_le_card_nsmul (univ : Finset (Fin q → ι))
    _ (H^q) (fun b _ ↦ he b)

@[simp] theorem record_zero (c : ι → ℝ) (D : ι → ι → ℝ) (h : ι → ℝ → ℝ) :
    recordCoeff c D h 0 = 1 := by
  simp [recordCoeff,recordWeight,interiorVolume,content]

end Occupation

end
end
end PolynomialVisits
