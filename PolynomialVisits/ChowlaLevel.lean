module

public import PolynomialVisits.SmallSign
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive central event and the Liouville bias for n² + 1 -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

open ArithmeticFunction UniqueFactorizationMonoid

def quadratic : ℤ[X] := X^2 + C 1

theorem irreducible_quadratic : Irreducible (quadratic.map (Int.castRingHom ℚ)) := by
  rw [quadratic,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_C]
  refine irreducible_of_degree_le_three_of_not_isRoot (by
    rw [natDegree_X_pow_add_C,mem_Icc]; omega) ?_
  intro r h
  have he : r^2+1 = 0 := by simpa [IsRoot] using h
  nlinarith [sq_nonneg r]

theorem regular_quadratic : Regular quadratic :=
  ⟨by rw [quadratic,natDegree_X_pow_add_C]; norm_num,irreducible_quadratic.separable⟩

theorem one_factor : factorCount quadratic = 1 := by
  rw [factorCount,normalizedFactors_irreducible irreducible_quadratic,Multiset.card_singleton]

theorem quadratic_eq (n : ℕ) : sizeValue quadratic n = n^2+1 := by
  rw [sizeValue,quadratic,eval_add,eval_pow,eval_X,eval_C,
    show (n:ℤ)^2 + 1 = ((n^2+1:ℕ):ℤ) by push_cast; rfl,Int.natAbs_natCast]

def quadraticSign (n : ℕ) := (liouville (n^2+1):ℝ)

theorem quadraticSign_norm (n : ℕ) : |quadraticSign n| = 1 := by
  simp [quadraticSign,liouville_apply (show n^2+1 ≠ 0 by omega),abs_pow]

def bias (x : ℝ) := (∑ n ∈ dyad x, quadraticSign n) / (dyad x).card

def positiveEvent (x : ℝ) (j n : ℕ) :=
  above x j (n^2+1) = j ∧ Even (low x j (n^2+1))

def positiveCount (x : ℝ) (j : ℕ) :=
  (((dyad x).filter (positiveEvent x j)).card:ℝ) / (dyad x).card

def threshold := 1 / (2 * √(2 * π))

theorem threshold_pos : 0 < threshold := by unfold threshold; positivity

theorem complex_one (h : 0 < E.card) : complexMean E (fun _ ↦ 1) = 1 := by
  simp [complexMean,show (E.card:ℂ) ≠ 0 by exact_mod_cast h.ne']

theorem bias_eq (x : ℝ) :
    complexMean (dyad x) (full quadratic (fun _ ↦ 1)) = (bias x:ℂ) := by
  simp [complexMean,full,quadratic_eq,bias,quadraticSign]

theorem atom_eq (x : ℝ) (j : ℕ) :
    atom (dyad x) (largeCount quadratic x) (fun _ ↦ 1) (smallSign quadratic x) j false j =
      (positiveCount x j:ℂ) := by
  unfold atom complexMean positiveCount
  push_cast
  rw [←sum_boole]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  simp [small_pos,largeCount,quadratic_eq,positiveEvent,and_comm]
  congr 1

def centralError (x : ℝ) (j : ℕ) :=
  √(j:ℝ) * positiveCount x j - threshold * (1 + (-1:ℝ)^j * bias x)

theorem central_identity (hx : 0 < (dyad x).card) (j : ℕ) :
    peakError (dyad x) (largeCount quadratic x) (fun _ ↦ 1) (full quadratic (fun _ ↦ 1))
      (smallSign quadratic x) (factorCount quadratic) j false j = (centralError x j:ℂ) := by
  rw [peakError,atom_eq,coefficient,complex_one hx,bias_eq,one_factor]
  simp [gaussian,centralError,threshold,splitWeight,sign,parity]
  ring

theorem central_bound : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ T : Finset ℕ, T ⊆ indices x → ∑ j ∈ T, (centralError x j)^2 / (j:ℝ) ≤ C := by
  obtain ⟨C,h⟩ := small_sign regular_quadratic
  refine ⟨C,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ)] with x he hx
  have hh : 0 < (dyad x).card := by
    exact_mod_cast ((exp_pos _).trans_le (interval_size hx))
  have hb := (he (fun _ ↦ 1) (fun _ _ ↦ by simp)).1
  intro T ht
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))).trans ((sum_le_sum ?_).trans hb.2)
  intro j hj
  have hd := hb.1 j hj false j
  rw [central_identity hh j,Complex.norm_real,Real.norm_eq_abs] at hd
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem fixed_indices (T : Finset ℕ) (ht : ∀ j ∈ T, 0 < j) :
    ∀ᶠ x : ℝ in atTop, T ⊆ indices x := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually
    (eventually_ge_atTop ((T.sup id:ℕ):ℝ))] with x h
  intro j hj
  exact mem_Icc.mpr ⟨ht j hj,Nat.le_floor ((Nat.cast_le.mpr
    (show j ≤ T.sup id from le_sup (f := id) hj)).trans h)⟩

end
end
end PolynomialVisits.Signs
