module

public import PolynomialVisits.ArithmeticConcentration
public import PolynomialVisits.LargeTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conditional distribution and mean as finite arithmetic averages -/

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
variable {R : Matched P s E W} {G : WithCounts R}
variable {m : ι → Bool} {z : Space ι W}

variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
  {R₀ : Matched P s (conditioned P s N (frozen L M) v) (observed L M B)}
  (G₀ : WithCounts R₀)
  (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
  (hb : 1 ≤ B) (hm : 32 ≤ M) (hz : 3/2 ≤ cutAt (exp L) M)

variable {A α : ℝ} (hd : Carrier P s d) (ha : 0 ≤ A) (hr : log d ≤ A * L)

open MeasureTheory ProbabilityTheory

variable {F : ℝ} {a₀ n₀ h₀ : ℕ} (Hf : RateError P B F)
  (hα : 0 ≤ α) (hα' : α ≤ 1) (hn : (n₀:ℝ) + α ≤ M) (ha₀ : 1 ≤ a₀)

def raw {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool)
    (x : ℕ) (i : ι) := ∑ p ∈ observed L t B, count (m i) (order P s x p i)

omit [Fintype ι] in
theorem vector_eq (P : ι → ℤ[X]) (s : ι → ℤ) (L B t : ℝ) (m : ι → Bool) (x : ℕ) :
    vector P s L B t m x = asInt (raw P s L B t m x) := by
  funext i
  rw [vector,Finset.sum_apply,asInt,raw,Nat.cast_sum]
  rfl

def frequency (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ) (m : ι → Bool)
    (u : ι → ℕ) := average E (fun x ↦ flag (raw P s L B t m x = u))

omit [Fintype ι] in
theorem actualMean_nonneg (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ)
    (L B t : ℝ) (m : ι → Bool) (i : ι) : 0 ≤ actualMean P s E L B t m i := by
  simp only [actualMean,vector_eq,asInt,Int.cast_natCast,Relative.average]
  positivity

def meanRate {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (i : ι) : ℝ≥0 := ⟨_,actualMean_nonneg P s E L B t m i⟩

omit [Fintype ι] in
theorem meanRate_eq (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (i : ι) :
    (meanRate P s E L B t m i:ℝ) = actualMean P s E L B t m i := rfl

theorem finite_average (E : Finset ℕ) (f : ℕ → ℝ) :
    HasSum (fun x ↦ uniform E x * f x) (average E f) := by
  have he : average E f = ∑ x ∈ E, uniform E x * f x := by
    rw [Relative.average,sum_div]
    exact sum_congr rfl fun x hx ↦ by
      rw [uniform,flag,ite_eq_left hx,div_mul_eq_mul_div,one_mul]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun x hx ↦ by simp [uniform,flag,hx]

omit [Fintype ι] in
theorem frequency_event (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (u : ι → ℕ) :
    prob (uniform E) (fun x ↦ raw P s L B t m x = u) = frequency P s E L B t m u :=
  uniform_prob ..

omit [Fintype ι] in
theorem frequency_matched (P : ι → ℤ[X]) (s : ι → ℤ) (he : 0 < E.card)
    (L B t : ℝ) (m : ι → Bool) :
    PolynomialVisits.Matched (frequency P s E L B t m) (meanRate P s E L B t m) := by
  have hw := uniform_weight he
  have hf := frequency_event P s E L B t m
  have hg : frequency P s E L B t m = total (uniform E) (raw P s L B t m) :=
    funext fun u ↦ (hf u).symm.trans (total_as_prob ..).symm
  have hu := hw.partition (raw P s L B t m)
  rw [(uniform_sum he).tsum_eq,←hg] at hu
  refine ⟨⟨fun u ↦ (hw.prob_nonneg _).trans_eq (hf u),hu⟩,fun i ↦ ?_⟩
  have hs := finite_average E fun x ↦ (raw P s L B t m x i:ℝ)
  have hh := sum_push (fun u ↦ (u i:ℝ)) (raw P s L B t m) hf hs.summable
  rw [hs.tsum_eq] at hh
  simpa only [meanRate_eq,actualMean,vector_eq,asInt,Int.cast_natCast] using hh

theorem real_fourth (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (x : ℕ) :
    fluctuation P s E L B t m x ^ 4 =
      distanceSq (actualMean P s E L B t m) (raw P s L B t m x) ^ 2 := by
  rw [fluctuation,show (4:ℕ) = 2*2 by decide,pow_mul,euclid_sq]
  simp only [distanceSq,centeredHit,vector_eq,asInt,Int.cast_natCast]

include H hv hm hz Hf in
theorem Prescription.frequency_fourth (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool) :
    Fourth (frequency P s (conditioned P s N (frozen L M) v) L B t m)
      (fun i ↦ meanRate P s (conditioned P s N (frozen L M) v) L B t m i)
      t (actualFourth P C σ B F) := by
  let E := conditioned P s N (frozen L M) v
  let u := actualMean P s E L B t m
  have hh : Moment (uniform E)
      (fun x ↦ distanceSq u (raw P s L B t m x)^2) (actualFourth P C σ B F * t^2) := by
    have hg := (H.actual_concentration hv hm hz Hf ht m).fourth
    simp_rw [real_fourth] at hg
    exact hg
  have he := Moment.push (H := fun y ↦ distanceSq u y^2)
    (raw P s L B t m) hh (frequency_event P s E L B t m)
  have hw := frequency_matched P s H.exists_cell L B t m
  exact he.finite (Weight.of_sum hw.nonneg hw.total) (fun _ ↦ sq_nonneg _)

theorem WithCounts.lawGrid_eq {R : Matched P s E (observed L M B)}
    (G : WithCounts R) (hl : 0 < L) (ht : t ≤ M) (m : ι → Bool) :
    lawGrid G.measure (actual P s L t m) = frequency P s E L B t m := by
  funext u
  change G.measure.real {z | readCounts P s (observed L M B) L t m z.1.1 = asInt u} = _
  rw [G.sample_prob (fun x ↦ readCounts P s (observed L M B) L t m x = asInt u)]
  simp_rw [readCounts_eq hl ht,vector_eq,asInt_injective.eq_iff]
  exact frequency_event ..

end
end
end PolynomialVisits.Valuations
