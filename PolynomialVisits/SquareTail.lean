module

public import PolynomialVisits.SquareGrowth
public import PolynomialVisits.PartsBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the large squares for any quadratic polynomial -/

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

open Relative
variable {η C A δ : ℝ} {d p K : ℕ} {g : ℕ → ℝ}
variable {D : ℝ}

theorem square_point (hx : 1 < x) (hD : 0 ≤ D) (hn : sizeValue P n ≠ 0)
    (hb : (sizeValue P n:ℝ) ≤ (D*x)^2) (j : ℕ) :
    ‖squareWeight P n - truncatedWeight P x j n‖ ≤
      ∑ p ∈ largePrimes x D j, flag (p^2 ∣ sizeValue P n) := by
  have hx' := zero_lt_one.trans hx
  have hw (p : ℕ) (_ : p ∈ largePrimes x D j) := (flag_bounds (p^2 ∣ sizeValue P n)).1
  rw [squareWeight,truncatedWeight,←Int.cast_pow]
  by_cases hs : Squarefree (sizeValue P n)
  · have hh : truncated x j (sizeValue P n) := by
      intro p hp
      rw [sq]
      exact Nat.squarefree_iff_prime_squarefree.mp hs _ ((mem_early hx').mp hp).1
    rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs,Int.cast_one,flag,ite_eq_left hh,
      Complex.ofReal_one,sub_self,norm_zero]
    exact sum_nonneg hw
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  by_cases hh : truncated x j (sizeValue P n)
  · have he := mt Nat.squarefree_iff_prime_squarefree.mpr hs
    push Not at he
    obtain ⟨p,hp,hd⟩ := he
    rw [←sq] at hd
    have hu : (p:ℝ)^2 ≤ (D*x)^2 := by
      refine le_trans ?_ hb
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have ht : p ∈ largePrimes x D j := (large_iff hx' hD).mpr ⟨hp,
      lt_of_not_ge (fun h ↦ hh p ((mem_early hx').mpr ⟨hp,h⟩) hd),
      le_of_sq_le_sq hu (by positivity)⟩
    refine le_trans ?_ (single_le_sum hw ht)
    simp [flag,hd,hh]
  simpa [flag,hh] using sum_nonneg hw

theorem dyad_lower (hx : 2 ≤ x) : x ≤ 2*((dyad x).card:ℝ) := by
  have hh : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.floor_mono (by linarith)
  rw [dyad,Nat.card_Ioc,Nat.cast_sub hh]
  linarith [Nat.floor_le (show 0 ≤ x by linarith),Nat.lt_floor_add_one (2*x)]

def squareGap (P : ℤ[X]) (x : ℝ) (j : ℕ) :=
  ∑ n ∈ dyad x, ‖squareWeight P n - truncatedWeight P x j n‖

theorem square_count (H : RootLimit (singlePoly P) C) (hx : 2 ≤ x) (hD : 0 ≤ D) (hxD : D ≤ x)
    (hn : ∀ n ∈ dyad x, sizeValue P n ≠ 0)
    (hb : ∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ (D*x)^2) (j : ℕ) :
    squareGap P x j * log (cutAt x j) ≤
      ((dyad x).card:ℝ) * (C * (8*(2+j)+4) + C * (2*D*log 4)) := by
  have hx' : 1 < x := by linarith
  have hC := H.pos
  have hz := log_pos (lower_cut hx' j)
  have he := sum_le_sum (s := dyad x) fun n h ↦ square_point hx' hD (hn n h) (hb n h) j
  rw [sum_comm] at he
  have hi := he.trans (sum_le_sum fun p hp ↦ one_square H x
    ((large_iff (zero_lt_one.trans hx') hD).mp hp).1)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hi
  refine (mul_le_mul_of_nonneg_right hi hz.le).trans ?_
  have h₁ := large_inverses hx' hD hxD j
  have h₂ := (large_card hx' hD j).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (dyad_lower hx) hD) (log_nonneg (by norm_num)))
  have ht := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Nat.cast_nonneg (dyad x).card) hC)
  have hu := mul_le_mul_of_nonneg_left h₂ hC
  simp only [←mul_sum,div_eq_mul_inv,one_mul] at ht ⊢
  linarith

theorem square_gap (hP : Regular P) (hd : P.natDegree ≤ 2) (j : ℕ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, squareGap P x j ≤ δ * (dyad x).card := by
  obtain ⟨D,hD,hb⟩ := quadratic_growth hd
  obtain ⟨C,H⟩ := limit_exists hP.family
  let R := C * (8*(2+j)+4) + C * (2*D*log 4)
  have he := (tendsto_log_atTop.comp (cut_grows j)).const_mul_atTop hδ
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop D,eventual_value hP.ne,
    he.eventually (eventually_ge_atTop R)] with x hx hxD hn h
  have hw := square_count H hx (zero_le_one.trans hD) hxD
    (fun n hh ↦ Int.natAbs_ne_zero.mpr (hn n hh)) (hb x (by linarith)) j
  change R ≤ δ * log (cutAt x j) at h
  refine le_of_mul_le_mul_right ?_ (log_pos (lower_cut (by linarith : 1 < x) j))
  exact hw.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (dyad x).card)).trans_eq (by ring))

theorem square_change (hP : Regular P) (hd : P.natDegree ≤ 2) (j : ℕ) (hδ : 0 < δ)
    (ha : 0 ≤ A) : ∀ᶠ x : ℝ in atTop, ∀ η : ℝ, ∀ a, moderate A a →
    ‖initialMean P x η j (squareWeight P) a -
      initialMean P x η j (truncatedWeight P x j) a‖ ≤ δ := by
  obtain ⟨B,hB,h⟩ := dyad_bound P
  let U := (1+A)^(B*exp j)
  have hu : 0 < U := by unfold U; positivity
  filter_upwards [square_gap hP hd j (div_pos hδ hu),h,eventual_value hP.ne,
    eventually_ge_atTop (4:ℝ)] with x he hb hn hx
  intro η a hw
  have hm := Nat.cast_pos.mp ((exp_pos _).trans_le (interval_size hx))
  rw [initialMean,initialMean,complexMean,complexMean,←sub_div,←sum_sub_distrib,
    norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hm)]
  refine (norm_sum_le ..).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right he hu.le).trans_eq ?_))
  · rw [squareGap,sum_mul]
    refine sum_le_sum fun n hi ↦ ?_
    rw [←sub_mul,←sub_mul,norm_mul,norm_mul,sign_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (divisor_partial_bound (by linarith : 1 < x)
      (Int.natAbs_ne_zero.mpr (hn n hi)) (hb n hi) ha hw j η) (norm_nonneg _)
  field_simp

/-- The full squarefree weight works at every degree up to two, including reducible
separable quadratics. Coefficients and weights may be chosen at each sample size. -/
theorem removed_square (hP : Regular P) (hd : P.natDegree ≤ 2) (hη : 0 < η) (ha : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∀ a, moderate A a →
      ‖initialMean P x η j (squareWeight P) a‖ ≤ 2 * discard η j := by
  filter_upwards [removed hP hη ha] with j hj
  filter_upwards [hj,square_change hP hd j (discard_pos η j) ha.le] with x hx hh
  intro a hw
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hh η a hw) (hx a hw).2)

end Signs

end
end
end PolynomialVisits
