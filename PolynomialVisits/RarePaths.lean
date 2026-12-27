module

public import PolynomialVisits.ShortTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exceptional paths at a given moving level -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}
variable [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I]
  {C E : ℝ} {k : ℕ → ℤ} {b : ℤ}
variable (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T+(n-1:ℕ) ≤ M)
  (hc : Covered P s (observed L (T+(n-1:ℕ)) B) A)
variable {r : ∀ i, PolynomialVisits.Row (J i)} {x : ℝ}
  {l : ∀ i, Fin (r i).d → J i → ℤ}
  (hs : WeightedScheme (Pair J L M B) φ₁ r) (hl : ∀ i, Lifts (r i).map (l i))
  (hz : threshold J c σ B 0 (1/4) ≤ T)

def fault (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ) (L M B T x : ℝ) :=
  {z : Plans J L M B | x ≤ totalD P s L M B z ∨ ∃ i, changed P s L M B T i (z i)}

def faultPrice {r : ∀ i, PolynomialVisits.Row (J i)} (c : Constants I)
    (l : ∀ i, Fin (r i).d → J i → ℤ) (σ B : ℝ) :=
  tailPrice (r := r) c l σ B + Fintype.card I * 45 * 2

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem moving_error (hσ : 0 < σ) (ht : 1 ≤ T) (hu : 2000 / σ ≤ T) :
    exp (-(σ/2000 * T^2 * log (2+T))) ≤ T⁻¹ := by
  have hh := zero_lt_one.trans_le ht
  have he : 1 ≤ σ/2000 * T^2 := by
    have ha := (div_le_iff₀ hσ).mp hu
    have hb : 1 ≤ σ/2000 * T := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0))
      (show 0 ≤ σ/2000 by positivity)]
  have hs := le_mul_of_one_le_left (log_nonneg (show 1 ≤ 2+T by linarith)) he
  rw [←show exp (-log T) = T⁻¹ by rw [exp_neg,exp_log hh],exp_le_exp,neg_le_neg_iff]
  exact (log_le_log hh (by linarith)).trans hs

include hn ht in
omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem relative_error (hi : i < n) :
    √(T+i) * T⁻¹ ≤ 2*Short.rate n := by
  have hh : 1 ≤ T := (Nat.one_le_cast.mpr hn).trans ht
  have hp := zero_lt_one.trans_le hh
  have ha : √(T+i) ≤ 2*√T := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt hp.le]
    linarith [(Nat.cast_le.mpr hi.le : (i:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hp.le)).trans ?_
  rw [mul_assoc,show √T*T⁻¹ = (√T)⁻¹ by
    apply (mul_left_cancel₀ (sqrt_pos_of_pos hp).ne')
    rw [←mul_assoc,mul_self_sqrt hp.le,mul_inv_cancel₀ hp.ne',
      mul_inv_cancel₀ (sqrt_pos_of_pos hp).ne']]
  have he : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu : (√T)⁻¹ ≤ (√n)⁻¹ := by
    simpa using one_div_le_one_div_of_le (sqrt_pos_of_pos he) (sqrt_le_sqrt ht)
  exact mul_le_mul_of_nonneg_left (hu.trans (Short.level_le_rate hn)) (by norm_num)

include hn ht ht' D hz in
omit [∀ i, DecidableEq (J i)] [Nonempty I] in
theorem Prepared.changed_paths (hu : 2000 / σ ≤ T) (hi : i < n) :
    √(T+i)*G.pathLaw.real {z | ∃ i, changed P s L M B T i (z i)} ≤
      (Fintype.card I:ℝ)*45*2*Short.rate n := by
  have hh : 1 ≤ T := (Nat.one_le_cast.mpr hn).trans ht
  have he : T ≤ M := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht'
  have ha := (D.same_all G hz he).trans (mul_le_mul_of_nonneg_left
    (moving_error D.sigma hh hu) (by positivity))
  rw [G.path_mass]
  refine (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc _ 2]
  exact mul_le_mul_of_nonneg_left (relative_error hn ht hi) (by positivity)

include hn ht ht' D hz hs hl in
theorem Prepared.rare_paths (hu : 2000 / σ ≤ T) (hx : 0 ≤ x) (hx' : x ≤ T^2)
    (hx₀ : loss (jointRate J σ B) x ≤ (n:ℝ)⁻¹)
    (m : ∀ i, J i → Bool) (side : Bool) :
    Short.Rare G.pathLaw (scalarPath P s L M B T m φ₁ side) (fault P s L M B T x) T
      (faultPrice (r := r) c l σ B) n := by
  intro i hi u
  have ha : (n:ℝ)⁻¹ ≤ Short.rate n := by
    have hh : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
    have he : √n ≤ (n:ℝ) := by
      nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),one_le_sqrt.mpr hh]
    refine le_trans ?_ (Short.level_le_rate hn)
    simpa using one_div_le_one_div_of_le (zero_lt_one.trans_le (one_le_sqrt.mpr hh)) he
  have hh := D.level_tail G ht' hs hl hz hi hx hx' m side u
  have he := hh.trans (mul_le_mul_of_nonneg_left (hx₀.trans ha) (abs_nonneg _))
  have hg := D.changed_paths G hn ht ht' hz hu hi
  rw [faultPrice,add_mul]
  refine le_trans ?_ (add_le_add he hg)
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans (measureReal_union_le _ _))
    (sqrt_nonneg _)
  exact fun z h ↦ Or.imp_left (fun h' ↦ ⟨h.1,h'⟩) h.2

end Blocks

end
end
end PolynomialVisits
