module

public import PolynomialVisits.ArithmeticConcentration
public import PolynomialVisits.ProductPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower bound for two distinguished outcomes at each prime -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {R : Matched P s E W} {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
def primeLoss (ι : Type*) [Fintype ι] (C : ℝ) :=
  C + ((Fintype.card ι:ℝ)*C)^2

def commonPart (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) (i : ι) :=
  min (exactMass P s p 0) (exactMass P s p (firstHit i))

theorem commonPart_nonneg (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ) (i : ι) :
    0 ≤ commonPart P s p i :=
  le_min (exact_nonneg hp ..) (exact_nonneg hp ..)

theorem RootLimit.regular_part (H : RootLimit P C) (hp : p.Prime)
    (hs : separated P s p) (i : ι) :
    (hitRate P p i:ℝ) - primeLoss ι C / (p:ℝ)^2 ≤ commonPart P s p i := by
  have hc := H.pos
  have h₀ : (hitRate P p i:ℝ) ≤ hitTotal P p :=
    single_le_sum (f := fun i ↦ (hitRate P p i:ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) (mem_univ i)
  have he := pow_le_pow_left₀ (hitTotal_nonneg P p) (H.total_le hp) 2
  rw [div_pow] at he
  rw [commonPart,primeLoss,add_div]
  refine le_min ?_ ?_
  · apply le_trans _ (empty_lower hp P s)
    linarith [sq_nonneg (1-hitTotal P p),div_nonneg hc (sq_nonneg (p:ℝ))]
  · apply le_trans _ (H.single_lower hp hs i)
    linarith [div_nonneg (sq_nonneg ((Fintype.card ι:ℝ)*C)) (sq_nonneg (p:ℝ))]

theorem RootLimit.common_part (H : RootLimit P C) (hp : p.Prime)
    (hd : Carrier P s d) (i : ι) :
    (hitRate P p i:ℝ) ≤ commonPart P s p i +
      primeLoss ι C * (1/(p:ℝ)^2) + C * (if p ∣ d then (p:ℝ)⁻¹ else 0) := by
  rw [mul_one_div]
  have hc := H.pos
  by_cases hh : p ∣ d
  · rw [ite_eq_left hh,←div_eq_mul_inv]
    exact (H.hit_le hp s i).trans (le_add_of_nonneg_left
      (add_nonneg (commonPart_nonneg hp ..) (by unfold primeLoss; positivity)))
  rw [ite_eq_right hh,mul_zero,add_zero]
  linarith [H.regular_part hp (hd.2 p hp hh) i]

omit [Fintype ι] in
theorem intensity_sum (P : ι → ℤ[X]) (T : Finset ℕ) (i : ι) :
    intensity P T i = ∑ p ∈ T, (hitRate P p i:ℝ) :=
  sum_attach T (fun p ↦ (hitRate P p i:ℝ))

theorem RootLimit.summed_part (H : RootLimit P C) (hp : ∀ p ∈ T, p.Prime)
    (hd : Carrier P s d) (i : ι) :
    intensity P T i ≤ (∑ p ∈ T, commonPart P s p i) +
      primeLoss ι C * 2 + C * (∑ p ∈ T with p ∣ d, (p:ℝ)⁻¹) := by
  have hc := H.pos
  have hr := squared_reciprocals (T := T) (by norm_num : (0:ℝ) < 1)
    (fun p hx ↦ by exact_mod_cast (hp p hx).one_le)
  rw [div_one] at hr
  rw [intensity_sum,sum_filter]
  refine (sum_le_sum (fun p h ↦ H.common_part (hp p h) hd i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr
    (by unfold primeLoss; positivity))) le_rfl

omit [Fintype ι] in
theorem RootLimit.band_intensity (H : RootLimit P C) (h : Regime C c L u₀)
    (hb : 1 ≤ B) (t : ℝ) (i : ι) :
    (modelRate (P i) (exp L) B t:ℝ) ≤ intensity P (band L t u₀) i +
      C * ((8*B+12)*log (2+u₀)) := by
  have hu := band_subset (M := t) h.length.le hb h.size
  rw [←intensity_eq,intensity_sum,intensity_sum,←sum_sdiff hu,add_comm]
  refine add_le_add le_rfl ?_
  have hw := reciprocal_upper h hb (T := above L t B u₀) (fun _ hx ↦ mem_above hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw H.pos)
  rw [mul_sum]
  exact sum_le_sum (fun p hp ↦ (H.hit_le (mem_above hp).1 0 i).trans_eq (div_eq_mul_inv ..))

def deficit (ι : Type*) [Fintype ι] (C A B F : ℝ) :=
  F + 2 * primeLoss ι C + C*(200+2*A) + 3*C*(8*B+12)

theorem deficit_nonneg (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hb : 1 ≤ B) (hf : 0 ≤ F) : 0 ≤ deficit ι C A B F := by
  have := zero_lt_one.trans_le hb
  unfold deficit primeLoss
  positivity

theorem log_square (ht : 1 ≤ t) (hu : 1 ≤ u₀) (hb : u₀ ≤ 2*t^2) :
    log (2+u₀) ≤ 3*log (2+t) := by
  have hh : 2+u₀ ≤ (2+t)^3 := by nlinarith [show 0 ≤ t^3 from pow_nonneg (by linarith) _]
  have hw := log_le_log (by linarith) hh
  rw [log_pow] at hw
  norm_num at hw
  exact hw

end
end
end PolynomialVisits.Valuations
