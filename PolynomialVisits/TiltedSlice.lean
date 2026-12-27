module

public import PolynomialVisits.ArithmeticTilt
public import PolynomialVisits.IntegerTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local discrepancy tails for the model and individual shells for the arithmetic tilt -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {v : ℕ → ι → ℕ} {x : ℝ}
variable {A H₀ D₀ F J : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (G : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι J A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold J (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*J*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)


variable (hI : Inside L t m θ R δ) (hj : C ≤ J)
  (hJ : tiltCost C R (ratioCap δ) ≤ 4*J) (hγ : 2 * rankin u₀ L ≤ δ)
variable (ht₀ : sieveThreshold J (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)
  (hδ : ∀ u : ℝ, 1 ≤ u → u ≤ t^2 → 2 * rankin u L ≤ δ)

def tiltPeak (l : κ → ι → ℤ) (J C R δ σ B : ℝ) :=
  tiltedFactor l J C R δ σ B * chargeCost (Fintype.card ι)
    (tailRate ι σ B) (switchCost C R B)

omit [DecidableEq ι] [DecidableEq κ] in
theorem tiltPeak_nonneg (l : κ → ι → ℤ) (J C R δ : ℝ) (hs : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ tiltPeak l J C R δ σ B :=
  mul_nonneg (tiltedFactor_nonneg ..) (chargeCost_nonneg (tailRate_pos ι hs hb) ..)

include H hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ hx hx' hδ in
theorem Prescription.tilted_model (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.bias L t m θ) (fun z ↦
        Valuations.level φ L t m z.2 = k ∧ x ≤ discrepancy P s z) ≤
      tiltPeak l J C R δ σ B * loss (tailRate ι σ B/4) x := by
  have hc := tailRate_pos ι H.scale.positive hf.base
  have he := switchCost_nonneg H.scale.roots.pos ((radius_pos θ).trans hI.size) hf.base
  have hu := H.biased_model_level G hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ hx hx' hδ k
  refine hu.trans ?_
  rw [tiltPeak,mul_assoc]
  have hw := charge_loss hc he hx le_rfl (Fintype.card ι)
  have hn := mul_nonneg (chargeCost_nonneg hc (Fintype.card ι) (switchCost C R B))
    (show 0 ≤ loss (tailRate ι σ B/4) x from (exp_pos _).le)
  have hw' := hw.trans (mul_le_of_le_one_right hn (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (remainderRate_pos (half_pos hc)).le hx))))
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hw' (tiltedFactor_nonneg l J C R δ σ B)

def tiltedSliceCost (l : κ → ι → ℤ) (J C R δ σ B : ℝ) :=
  tiltedFactor l J C R δ σ B *
    chargeCost (Fintype.card ι + Fintype.card ι) (tailRate ι σ B) (R + switchCost C R B)

omit [DecidableEq ι] [DecidableEq κ] in
theorem tiltedSliceCost_nonneg (l : κ → ι → ℤ) (J C R δ : ℝ) (hs : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ tiltedSliceCost l J C R δ σ B :=
  mul_nonneg (tiltedFactor_nonneg ..) (chargeCost_nonneg (tailRate_pos ι hs hb) ..)

include H hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ hx hx' hδ in
theorem Prescription.charged_slice (k : κ → ℤ) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ x) :
    √t ^ Fintype.card κ * prob (G.charged L t m θ) (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = x) ≤
      tiltedSliceCost l J C R δ σ B *
        loss (tailRate ι σ B/4) y * exp (-(remainderRate (tailRate ι σ B/2)*x)) := by
  let Z := fun j : ι → ℤ ↦ fun z : ℕ × ListSpace ι (observed L M B) ↦
    Valuations.level φ L t m z.2 = k - φ j ∧ x ≤ discrepancy P s z
  have hc := tailRate_pos ι H.scale.positive hf.base
  have hw := tiltedFactor_nonneg l J C R δ σ B
  have hm := H.biased_model_level G hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ hx hx' hδ
  have hu : prob (G.charged L t m θ) (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = x) ≤
      exp (R*x) * prob (G.bias L t m θ) (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = x) := by
    refine hasSum_le (fun z ↦ ?_) ((G.charged_weight L t m θ).event _)
      (((G.bias_weight H.scale.roots hI).event _).mul_left _)
    unfold part
    split
    · rename_i h
      exact G.charge_bound L t m hI.size h.2.le
    simp
  refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  rw [mul_left_comm _ (exp _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (shift_union (G.bias_weight H.scale.roots hI) hx Z (by positivity : 0 ≤ √t ^ Fintype.card κ)
    (mul_nonneg (exp_pos _).le (mul_nonneg (by positivity) (mul_nonneg hw
      (show 0 ≤ loss (tailRate ι σ B) x from (exp_pos _).le))))
    ?_ (fun j ↦ hm (k-φ j))) (exp_pos _).le) ?_
  · intro z hz'
    refine ⟨_,gap_shift P s L t m z hz'.2.le,?_,hz'.2.ge⟩
    rw [eq_sub_iff_add_eq]
    exact (integer_model φ L t m z).symm.trans hz'.1
  have hr' := (radius_pos θ).trans hI.size
  have hb' := mul_le_mul_of_nonneg_left
    (charge_loss hc (add_nonneg hr' (switchCost_nonneg H.scale.roots.pos hr' hf.base))
      hy hy' (Fintype.card ι + Fintype.card ι)) hw
  rw [pow_add,add_mul R,exp_add] at hb'
  simpa only [tiltedSliceCost,mul_assoc,mul_left_comm,mul_comm] using hb'

def chargePeak (l : κ → ι → ℤ) (J C R δ σ B : ℝ) :=
  tiltedSliceCost l J C R δ σ B * expSeries (remainderRate (tailRate ι σ B/2))

omit [DecidableEq ι] [DecidableEq κ] in
theorem chargePeak_nonneg (l : κ → ι → ℤ) (J C R δ : ℝ) (hs : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ chargePeak l J C R δ σ B :=
  mul_nonneg (tiltedSliceCost_nonneg _ _ _ _ _ hs hb)
    (expSeries_pos (remainderRate_pos (half_pos (tailRate_pos ι hs hb)))).le

include H hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ hx hδ in
theorem Prescription.charged_short (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob (G.charged L t m θ) (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧
        x ≤ discrepancy P s z ∧ discrepancy P s z ≤ t^2) ≤
      chargePeak l J C R δ σ B * loss (tailRate ι σ B/4) x := by
  let S := (range (⌊t^2⌋₊+1)).filter (fun n : ℕ ↦ x ≤ (n:ℝ))
  let Z := fun n : ℕ ↦ fun z : ℕ × ListSpace ι (observed L M B) ↦
    integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = n
  let c := tailRate ι σ B
  let w := tiltedSliceCost l J C R δ σ B * loss (c/4) x
  have hc : 0 < c := tailRate_pos ι H.scale.positive hf.base
  have hw : 0 ≤ w := mul_nonneg (tiltedSliceCost_nonneg l J C R δ H.scale.positive hf.base)
    (exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (((G.charged_weight L t m θ).mono ?_).trans ((G.charged_weight L t m θ).finite_union S Z))
    (by positivity : 0 ≤ √t ^ Fintype.card κ)) ?_
  · intro z hz'
    obtain ⟨n,hn⟩ := discrepancy_integer P s z
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (hn.ge.trans hz'.2.2))),hz'.2.1.trans hn.le⟩,hz'.1,hn⟩
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun n : ℕ ↦ w * exp (-(remainderRate (c/2) * n))) ?_) ?_
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn₁)
    exact H.charged_slice G hv hf hd ha hr hz h₀ hφ ht hI hj hJ ht₀ (Nat.cast_nonneg n)
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (sq_nonneg t))) hδ k hx hn₂
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (expSeries_bound S (remainderRate_pos (half_pos hc))) hw).trans_eq ?_
  unfold w c chargePeak
  ring

end Valuations

end
end
end PolynomialVisits
