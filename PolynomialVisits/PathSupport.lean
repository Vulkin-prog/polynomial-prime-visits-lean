module

public import PolynomialVisits.PathHops
public import PolynomialVisits.HitWindow
public import PolynomialVisits.RadiusChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support and energy at the selected radius -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Short
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℤ}
  {T m C A R : ℝ} {n i j : ℕ} {k : ℕ → ℤ} {b w : ℤ}

variable {W : Ω → ℤ} {d : ℕ → ℝ} {P : ℝ}

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
theorem supported (hw : ∀ z, |(W z:ℝ)| ≤ R) {z : Ω}
    (h : z ∉ anyVisit X k R n) (d : ℕ → ℝ) :
    selected X k W d n z = 0 := by
  unfold selected response
  refine sum_eq_zero fun i hi ↦ ?_
  have he : ¬ |(X i z:ℝ) - k i| ≤ R := fun hh ↦ h ⟨i,mem_range.mp hi,hh⟩
  have ha : X i z ≠ k i+W z := by
    intro ht
    apply he
    rw [ht,Int.cast_add,add_sub_cancel_left]
    exact hw z
  have hb : X i z ≠ k i := by
    intro ht
    apply he
    rw [ht,sub_self,abs_zero]
    exact (abs_nonneg _).trans (hw z)
  simp [diff,pulse,ha,hb]

def energyPrice (C P : ℝ) := 528*C^2 * (4*P*depthPrice P)

def selectionPrice (C A P : ℝ) := energyPrice C P + watchPrice C A (8*P)

variable (D : Regular μ X T m C n) (hp : 1 ≤ P)
  (hw : ∀ z, |(W z:ℝ)| ≤ 2^depth P n) (hd : ∀ i, i < n → |d i| ≤ 2)

include D hp hd hw in
theorem Regular.select_energy (k : ℕ → ℤ) :
    cost μ T (selected X k W d n) ≤ energyPrice C P * n * (ell n*secondLog n) := by
  have hh (z) : |W z| ≤ (2:ℤ)^depth P n := by exact_mod_cast hw z
  refine (D.chain hd k hh).trans ?_
  have he := mul_le_mul_of_nonneg_left (depth_cost D.length hp) (show 0 ≤ 528*C^2*n by positivity)
  unfold energyPrice;linarith

include D hp in
theorem Regular.select_prob (hk : Follows k n m A) (ha : 0 ≤ A) :
    √T * μ.real (anyVisit X k (2^depth P n) n) ≤ watchPrice C A (8*P) * √n := by
  have h := zero_lt_one.trans_le hp
  refine D.any_visit hk ha (by positivity) ?_ (by positivity)
  exact (power_le D.length hp).trans
    ((mul_le_mul_of_nonneg_left (ell_sqrt D.length)
      (show 0 ≤ 4*P by positivity)).trans_eq (by ring))

theorem first_second {f : Ω → ℝ} {E : Set Ω} (hf : Integrable f μ)
    (hs : Integrable (fun z ↦ f z^2) μ) (he : ∀ z, z ∉ E → f z = 0) (g T : ℝ) :
    g * (√T * ∫ z, |f z| ∂μ) ≤ cost μ T f + g^2 * (√T * μ.real E) := by
  have hm := (Set.to_countable E).measurableSet
  have he' : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hm
  have hh (z) : g * |f z| ≤ f z^2 + g^2 * E.indicator (1 : Ω → ℝ) z := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz,Pi.one_apply]
      nlinarith [sq_abs (f z),sq_nonneg (g - |f z|),sq_nonneg g,sq_nonneg (f z)]
    simp [hz,he z hz]
  have hi := integral_mono (hf.abs.const_mul g) (hs.add (he'.const_mul (g^2))) hh
  simp only [Pi.add_apply,integral_add hs (he'.const_mul (g^2)),integral_const_mul,
    integral_indicator_one hm] at hi
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hi (sqrt_nonneg T)]

include D hp hw hd in
theorem Regular.select (hk : Follows k n m A) (ha : 0 ≤ A) :
    √T * (∫ z, |selected X k W d n z| ∂μ) ≤ selectionPrice C A P * n * rate n := by
  let g := √n * rate n
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr D.length
  have hh := rate_pos D.length
  have hg : 0 < g := mul_pos (sqrt_pos_of_pos hn) hh
  have he := first_second (μ := μ) (bounded (selected_le X k W d n))
    (selected_sq ..) (fun z h ↦ supported (X := X) (k := k) (n := n) hw h d) g T
  apply le_of_mul_le_mul_left _ hg
  refine he.trans ((add_le_add (D.select_energy hp hw hd k)
    (mul_le_mul_of_nonneg_left (D.select_prob hp hk ha) (sq_nonneg g))).trans ?_)
  rw [mul_assoc (energyPrice C P),←rate_square D.length,selectionPrice]
  unfold g
  have eq := congrArg (fun u : ℝ ↦ (energyPrice C P+watchPrice C A (8*P))*u*√n*(rate n)^2)
    (sq_sqrt hn.le)
  linarith only [eq]

end Short

end
end
end PolynomialVisits
