module

public import PolynomialVisits.SameInteger
public import PolynomialVisits.RoughDivisor
public import PolynomialVisits.GaussianShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two shifted values in a projected level estimate -/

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
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {a : Bool → ℤ} {φ : (Bool → ℤ) →+ (κ → ℤ)}

theorem projected_bounded (hP : Regular P) (hφ : Function.Surjective φ)
    (a : Bool → ℤ) (x B : ℝ) (j : ℕ) :
    BddAbove (Set.range fun k ↦ |gridGap (repeated P) (offsets a x)
      (range (dyad x).card) (log x) B 0 (fun _ ↦ true) φ j k|^2) := by
  let V := diffusion φ (multiplicity (repeated P))
  have hv : V.PosDef := diffusion_pos hφ (repeated_family hP).positive
  refine ⟨(atomScale (Fintype.card κ) j + Occupation.center V)^2,?_⟩
  rintro _ ⟨k,rfl⟩
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
  · have hh (f : ℕ → Prop) : |average (range (dyad x).card) (fun n ↦ flag (f n))| ≤ 1 := by
      rw [average,abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ ↦ (flag_bounds _).1))
        (Nat.cast_nonneg _))]
      by_cases he : (dyad x).card = 0
      · simp [he]
      rw [div_le_iff₀ (by rw [card_range]; positivity),one_mul]
      exact (sum_le_card_nsmul _ _ 1 (fun _ _ ↦ (flag_bounds _).2)).trans_eq (by simp)
    rw [abs_mul,abs_of_nonneg (atomScale_nonneg _ _)]
    exact mul_le_of_le_one_right (atomScale_nonneg _ _) (hh _)
  unfold normalProfile
  rw [←neg_neg (modelOffset _ _ _ _),Occupation.gaussValue_neg,abs_mul,
    abs_of_pos (Occupation.center_pos hv),abs_of_pos (Occupation.rho_pos _ _)]
  exact mul_le_of_le_one_right (Occupation.center_pos hv).le (Occupation.rho_le hv _)

def readPair (P : ℤ[X]) (a : Bool → ℤ) (x : ℝ) (j n : ℕ) (i : Bool) : ℤ :=
  largeCount (atShift P a i) x j n

omit [Fintype κ] [DecidableEq κ] in
theorem pair_proportion (hx : 0 < x)
    (hb : ∀ i, ∀ n ∈ dyad x, (sizeValue (atShift P a i) n:ℝ) ≤ exp (log x * B))
    (φ : (Bool → ℤ) →+ (κ → ℤ)) (j : ℕ) (k : κ → ℤ) :
    projectedFreq (repeated P) (offsets a x) (range (dyad x).card) (log x) B
      (j+0) (fun _ ↦ true) φ k =
    average (dyad x) (fun n ↦ flag (φ (readPair P a x j n) = k)) := by
  rw [projectedFreq,←reindex_real,average,average]
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  have h : vector (repeated P) (offsets a x) (log x) B (j+0) (fun _ ↦ true) z =
      readPair P a x j (origin x z) := by
    funext i
    rw [add_zero,vector_eq]
    simp only [readPair,largeCount,high_eq hx (hb i _ (in_interval hz))]
    simp [raw,asInt,Valuations.count,Valuations.order,shift_eval,sizeValue]
  simp only [Function.comp_apply,h]

theorem pair_law (hP : Regular P) (ha : RelativelyPrime (repeated P) a)
    (hφ : Function.Surjective φ) (hκ : 0 < Fintype.card κ) :
    ∃ Q : ℝ, ∀ᶠ x : ℝ in atTop, ∀ k : ℕ → κ → ℤ,
      ∑ j ∈ indices x, 1 / (√(j:ℝ))^Fintype.card κ *
        |(√(j:ℝ))^Fintype.card κ * average (dyad x)
          (fun n ↦ flag (φ (readPair P a x j n) = k j)) -
            normalProfile φ (multiplicity (repeated P)) j (k j)|^2 ≤ Q := by
  obtain ⟨B,hB,h⟩ := shifted_setting hP ha
  obtain ⟨Q,R,T,hc⟩ := Valuations.local_laws (repeated_family hP)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1/2) hB hφ hκ
  refine ⟨Q,?_⟩
  filter_upwards [h,eventually_time T,tendsto_log_atTop.eventually hc,eventually_gt_atTop 0]
    with x hx ht hu h0
  intro k
  have hd := hu hx.1 ht.1 le_rfl zero_le_one (by simpa using ht.2 :
    (⌊log (log x)⌋₊:ℝ) + 0 ≤ lastTime x) (Finset.Subset.refl _) (fun _ ↦ true)
  rw [hx.2.1] at hd
  refine (sum_le_sum ?_).trans hd.1
  intro j hj
  refine mul_le_mul_of_nonneg_left ?_
    (by positivity : 0 ≤ 1 / (√(j:ℝ))^Fintype.card κ)
  refine le_trans (le_of_eq ?_) (le_ciSup (projected_bounded hP hφ a x B j) (k j))
  rw [gridGap,pair_proportion h0 hx.2.2.1]
  rfl

end Signs

end
end
end PolynomialVisits
