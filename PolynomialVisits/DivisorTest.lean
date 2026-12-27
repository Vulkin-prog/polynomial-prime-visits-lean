module

public import PolynomialVisits.LargeRemainder
public import PolynomialVisits.SparseLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # What the open large-divisor cancellation would imply -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

variable {J : Set ℕ} {η δ : ℝ} {V : ℝ → ℕ → ℂ}

def SquareChoice (P : ℤ[X]) (W : ℕ → ℂ) :=
  W = (fun _ ↦ 1) ∨ (P.natDegree ≤ 2 ∧ W = squareWeight P)

theorem SquareChoice.bounded (hw : SquareChoice P W) (n : ℕ) : ‖W n‖ ≤ 1 := by
  rcases hw with rfl|⟨_,rfl⟩
  · simp
  exact square_bound _ _

theorem SquareChoice.early_sum (hw : SquareChoice P W) (hP : Regular P) (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ k,
      ‖initialMean P x η j W (divisorCoeff k)‖ ≤ 2*discard η j := by
  rcases hw with rfl|⟨hd,rfl⟩
  · filter_upwards [removed hP hη (by norm_num : (0:ℝ) < 2)] with j hj
    filter_upwards [hj] with x hx
    exact fun k ↦ (hx _ (coeff_moderate k)).1.trans (by linarith [discard_pos η j])
  filter_upwards [removed_square hP hd hη (by norm_num : (0:ℝ) < 2)] with j hj
  filter_upwards [hj] with x hx
  exact fun k ↦ hx _ (coeff_moderate k)

theorem discard_small (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, √(j:ℝ) * (2*discard η j) ≤ δ := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (η/4000)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hδ))] with j hj
  change (j:ℝ)^(1/2:ℝ) * exp (-(η/4000)*j) < δ/2 at hj
  rw [←sqrt_eq_rpow] at hj
  have he : discard η j ≤ exp (-(η/4000)*j) := by
    refine exp_le_exp.mpr ?_
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ η/4000*j)
      (one_le_exp_iff.mpr (Nat.cast_nonneg (α := ℝ) j))
    linarith
  linarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg (j:ℝ))]

/-- The order of the two limits is part of the hypothesis. -/
def RemainderBound (P : ℤ[X]) (η : ℝ) (W : ℕ → ℂ) (J : Set ℕ) :=
  limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * ‖remainderMean P x η j (factorCount P*j) W‖:ℝ) : EReal))
    atTop) (atTop ⊓ 𝓟 J) ≤ 0

theorem RemainderBound.small (h : RemainderBound P η W J) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, j ∈ J → ∀ᶠ x : ℝ in atTop,
      √(j:ℝ) * ‖remainderMean P x η j (factorCount P*j) W‖ ≤ δ := by
  unfold RemainderBound at h
  have hh := eventually_lt_of_limsup_lt (lt_of_le_of_lt h
    (show (0:EReal) < (δ:EReal) by exact_mod_cast hδ))
  rw [Filter.eventually_inf_principal] at hh
  filter_upwards [hh] with j hj
  intro he
  filter_upwards [eventually_lt_of_limsup_lt (hj he)] with x hx
  exact (EReal.coe_lt_coe_iff.mp hx).le

theorem divisor_test (hP : Regular P) (hw : SquareChoice P W) (hη : 0 < η)
    (hJ : Harmonic J) (h : RemainderBound P η W J) :
    Tendsto (fun x ↦ complexMean (dyad x) (full P W)) atTop (𝓝 0) := by
  refine central_test (V := fun _ ↦ full P W) hP hJ
    (Eventually.of_forall fun _ ↦ full_bound P (fun n _ ↦ hw.bounded n)) ?_
  intro e he
  filter_upwards [hw.early_sum hP hη,discard_small hη (half_pos he),
    h.small (half_pos he)] with j hj hu ht
  intro hj'
  filter_upwards [hj,ht hj',eventual_value hP.ne,eventually_gt_atTop (0:ℝ)] with x hx hh hn hx'
  have hb := norm_add_le (initialMean P x η j W (divisorCoeff (factorCount P*j)))
    (remainderMean P x η j (factorCount P*j) W)
  rw [split_mean hx' hn,norm_mul,parity_norm,one_mul] at hb
  unfold centralMass
  refine (mul_le_mul_of_nonneg_left (hb.trans (add_le_add (hx _) le_rfl))
    (sqrt_nonneg _)).trans ?_
  linarith

open Asymptotics ArithmeticFunction

/-- The hypothesis here is the open cancellation in (unknown), restricted to
any one divergent harmonic subseries if desired. -/
theorem chowla_divisors_on (hη : 0 < η) (hJ : Harmonic J)
    (h : RemainderBound quadratic η (fun _ ↦ 1) J) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) := by
  have ht := divisor_test regular_quadratic (Or.inl rfl) hη hJ h
  have hu := (Complex.continuous_re.tendsto 0).comp ht
  apply little_o
  simpa only [Function.comp_def,bias_eq,Complex.ofReal_re,Complex.zero_re] using hu

theorem chowla_divisors (hη : 0 < η)
    (h : limsup (fun j : ℕ ↦ limsup
      (fun x : ℝ ↦ ((√(j:ℝ) * ‖remainderMean quadratic x η j j (fun _ ↦ 1)‖:ℝ) : EReal))
      atTop) atTop ≤ 0) :
    (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (liouville (n^2+1):ℝ)) =o[atTop] (fun x ↦ x) := by
  apply chowla_divisors_on hη all_levels
  simpa only [RemainderBound,Filter.principal_univ,inf_top_eq,one_factor,one_mul] using h

end Signs

end
end
end PolynomialVisits
