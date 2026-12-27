module

public import PolynomialVisits.GapMesh
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic sampling of planar gaps -/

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

def logSpan (T : ℕ) := log ((T:ℝ)+1)
def logGap (T : ℕ) (u : ℝ) := ⌊exp (u * logSpan T)⌋₊
def logFix (j : ℕ) := 1 / ((j:ℝ) * (logSpan j - log (j:ℝ)))

theorem span_pos (ht : 0 < T) : 0 < logSpan T :=
  Real.log_pos (by simp [ht])

theorem span_limit : Tendsto logSpan atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem span_gt (hj : 0 < j) : log j < logSpan j :=
  log_lt_log (by positivity) (by linarith)

theorem log_cell (ht : 0 < T) (hj : 0 < j) :
    logGap T ⁻¹' {j} =
      Set.Ico (log j / logSpan T) (logSpan j / logSpan T) := by
  ext u
  rw [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Ico,div_le_iff₀ (span_pos ht),
    lt_div_iff₀ (span_pos ht),log_le_iff_le_exp (by positivity),
    show logSpan j = log ((j:ℝ)+1) from rfl,lt_log_iff_exp_lt (by positivity),
    ← Nat.le_floor_iff (exp_pos _).le,← Nat.cast_one (R := ℝ),← Nat.cast_add,
    ← Nat.floor_lt (exp_pos _).le,logGap]
  omega

theorem log_fix_bounds (hj : 0 < j) : 1 ≤ logFix j ∧ logFix j ≤ 1 + 1/(j:ℝ) := by
  have hp := sub_pos.mpr (span_gt hj)
  have he : log ((j+1:ℝ)/j) = logSpan j - log j :=
    log_div (by positivity) (by positivity)
  have hb := log_le_sub_one_of_pos (show 0 < (j+1:ℝ)/j by positivity)
  have ha := one_sub_inv_le_log_of_pos (show 0 < (j+1:ℝ)/j by positivity)
  rw [he] at hb ha
  have h₁ : logSpan j - log j ≤ 1/(j:ℝ) :=
    hb.trans_eq (by field_simp; ring)
  have h₂ : 1/(j+1:ℝ) ≤ logSpan j - log j :=
    le_trans (le_of_eq (by rw [inv_div]; field_simp; ring)) ha
  rw [logFix,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₁
  · rw [← mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp h₂

theorem log_mesh : Mesh 2 logGap logSpan logFix := by
  constructor
  · intro T
    unfold logGap
    fun_prop
  · intro T ht u hu
    obtain ⟨hl,hh⟩ := mem_Icc.mp hu
    have hu' : u ∈ Set.Ico (log (logGap T u) / logSpan T)
        (logSpan (logGap T u) / logSpan T) := by rw [← log_cell ht hl]; rfl
    have hp : (1:ℝ) ≤ logGap T u := by exact_mod_cast hl
    have hq : logSpan (logGap T u) ≤ logSpan T :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hh 1)
    rw [abs_of_nonneg ((div_nonneg (Real.log_nonneg hp) (span_pos ht).le).trans hu'.1)]
    exact hu'.2.le.trans ((div_le_iff₀ (span_pos ht)).mpr (by simpa using hq))
  · intro T ht j hj
    have hp : 0 < j := (mem_Icc.mp hj).1
    have hs := sub_pos.mpr (span_gt hp)
    rw [log_cell ht hp,volume_real_Ico,← sub_div,
      max_eq_left (div_nonneg hs.le (span_pos ht).le),
      atomScale,sq_sqrt (Nat.cast_nonneg _),logFix]
    field_simp
  · intro j hj
    obtain ⟨h,h'⟩ := log_fix_bounds hj
    rw [abs_of_pos (zero_lt_one.trans_le h)]
    have he : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith [one_div_le_one_div_of_le zero_lt_one he]
  · have hh : Tendsto (fun j : ℕ ↦ 1 + 1/(j:ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      ((eventually_gt_atTop 0).mono fun _ hj ↦ (log_fix_bounds hj).1)
      ((eventually_gt_atTop 0).mono fun _ hj ↦ (log_fix_bounds hj).2)

theorem logGap_tendsto {u : ℝ} (hu : 0 < u) : Tendsto (fun T ↦ logGap T u) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (span_limit.const_mul_atTop hu))

theorem logGap_upper (u : ℝ) (T : ℕ) :
    (logGap T u:ℝ) ≤ exp (u * logSpan T) := Nat.floor_le (exp_pos _).le

theorem logGap_lower (u : ℝ) (T : ℕ) :
    exp (u * logSpan T) < (logGap T u:ℝ) + 1 := Nat.lt_floor_add_one _

theorem exp_separation {u v : ℝ} (h : u < v) :
    Tendsto (fun T ↦ exp (u * logSpan T) / exp (v * logSpan T)) atTop (𝓝 0) := by
  have he := (tendsto_exp_atTop.comp (span_limit.const_mul_atTop (sub_pos.mpr h))).inv_tendsto_atTop
  exact he.congr fun T ↦ by
    simp only [Pi.inv_apply,Function.comp_apply,sub_mul,exp_sub,inv_div]

theorem logGap_small {u v : ℝ} (h : u < v) :
    Tendsto (fun T ↦ (logGap T u:ℝ) / exp (v * logSpan T)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (exp_separation h)
    (fun _ ↦ by positivity) (fun T ↦ div_le_div_of_nonneg_right (logGap_upper u T) (exp_pos _).le)

theorem logGap_asymp {u : ℝ} (h : 0 < u) :
    Tendsto (fun T ↦ (logGap T u:ℝ) / exp (u * logSpan T)) atTop (𝓝 1) := by
  have hl : Tendsto (fun T ↦ 1 - 1 / exp (u * logSpan T)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (exp_separation h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro T
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (exp_pos _),one_mul]
    exact (logGap_lower ..).le
  · intro T
    rw [div_le_iff₀ (exp_pos _),one_mul]
    exact logGap_upper ..

def interior (q : ℕ) : Set (Fin q → ℝ) := Set.univ.pi (fun _ ↦ Set.Ioo 0 1)

theorem mem_interior : x ∈ interior q ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp [interior,Set.mem_pi]

theorem log_inside (hx : x ∈ interior q) :
    ∀ᶠ T in atTop, logGap T ∘ x ∈ simplex q T := by
  have hg (i : Fin q) := logGap_tendsto ((mem_interior.mp hx i).1)
  have he : Tendsto (fun T ↦ ∑ i, (logGap T (x i):ℝ) / exp (1 * logSpan T)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ logGap_small ((mem_interior.mp hx i).2)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    eventually_all.mpr fun i ↦ (hg i).eventually (eventually_gt_atTop 0)] with T ht hp
  rw [← sum_div,div_lt_iff₀ (exp_pos _),one_mul,one_mul,logSpan,
    Real.exp_log (by positivity),← Nat.cast_sum] at ht
  exact mem_simplex.mpr ⟨hp,Nat.le_of_lt_succ (by exact_mod_cast ht)⟩

theorem log_outside (hx : x ∉ interior q) (hn : ∀ i, x i ≠ 0) (ht : 0 < T) :
    logGap T ∘ x ∉ simplex q T := by
  intro h
  apply hx
  refine mem_interior.mpr fun i ↦ ?_
  have hi := mem_Icc.mp (mem_tuples.mp (mem_filter.mp h).1 i)
  change 1 ≤ logGap T (x i) ∧ logGap T (x i) ≤ T at hi
  have hu : (1:ℝ) ≤ logGap T (x i) := by exact_mod_cast hi.1
  have hh : exp (x i * logSpan T) < exp (1 * logSpan T) := by
    rw [one_mul,show exp (logSpan T) = T+1 from exp_log (by positivity)]
    exact (logGap_lower ..).trans_le (by exact_mod_cast Nat.add_le_add_right hi.2 1)
  refine ⟨lt_of_le_of_ne ?_ (hn i).symm,lt_of_mul_lt_mul_right (exp_lt_exp.mp hh)
    (span_pos ht).le⟩
  have ha := Real.one_le_exp_iff.mp (hu.trans (logGap_upper ..))
  exact nonneg_of_mul_nonneg_left ha (span_pos ht)

end Occupation

end
end
end PolynomialVisits
