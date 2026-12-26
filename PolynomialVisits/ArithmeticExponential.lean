module

public import PolynomialVisits.ArithmeticMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centered exponential bounds directly on the conditioned arithmetic sample -/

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

def width (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  min (1/8) (distanceRate ι C σ B/4)

theorem width_pos (ι : Type*) [Fintype ι] (hc : 0 ≤ C) (hs : 0 < σ) (hb : 1 ≤ B) :
    0 < width ι C σ B := lt_min (by norm_num)
      (div_pos (distanceRate_bounds ι hs hc hb).1 (by norm_num))

theorem exp_sum_le {θ x y z u D : ℝ} (hd : |x-y| ≤ D) (hw : 2*|θ| ≤ u) :
    exp (θ*(x-z)) ≤ exp (2*θ*(y-z)) + exp (u*D) := by
  have hc := (abs_nonneg _).trans hd
  have he := mul_le_mul hw hd (abs_nonneg _) ((by positivity : 0 ≤ 2*|θ|).trans hw)
  rw [mul_assoc,←abs_mul] at he
  rcases le_total (θ*(x-y)) (θ*(y-z)) with h|h
  · exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
  exact (exp_le_exp.mpr (by linarith [le_abs_self (θ*(x-y))])).trans
    (le_add_of_nonneg_left (exp_pos _).le)

include H hv hm hz hb in
theorem Prescription.centered_exp (ht : t ≤ M) (m : ι → Bool) (i : ι)
    {θ : ℝ} (hθ : |θ| ≤ width ι C σ B) :
    Moment (uniform (conditioned P s N (frozen L M) v))
      (fun x ↦ exp (θ*((vector P s L B t m x i:ℝ) - modelRate (P i) (exp L) B t)))
      (exp ((2*θ)^2*(modelRate (P i) (exp L) B t:ℝ) + 32*C*|2*θ|) +
        distanceMoment ι C σ B) := by
  obtain ⟨R,_⟩ := H.construct B
  have hd := H.exponential_moment R hv hb (by linarith) hz
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hθ
  have hu : |2*θ| ≤ 1/4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have h := observed_mono (B := B) (by linarith [H.scale.length] : 0 < L) ht
  have he := matched_scalar R H.scale.roots h i (m i) hu
  rw [←intensity_eq]
  refine Moment.push Prod.fst ?_ (matched_image R)
  refine (he.add hd).mono R.weight (fun _ ↦ (exp_pos _).le) ?_
  intro z
  rw [vector_hits]
  exact exp_sum_le (matched_deviation h P s i (m i) z) (by linarith)

def envelopeCost (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  exp |centerCost ι C σ B| * 2 * (exp (64*C) + |distanceMoment ι C σ B|)

theorem envelopeCost_pos (ι : Type*) [Fintype ι] (C σ B : ℝ) :
    0 < envelopeCost ι C σ B := by unfold envelopeCost; positivity

theorem scalar_exp_bound {θ z u a D₀ : ℝ} (hc : 0 ≤ C) (ht : |θ| ≤ 1) (ha : 0 ≤ a)
    (hu : u ≤ a) (hz : z = 4*θ^2*a) :
    exp ((2*θ)^2*u + 32*C*|2*θ|) + D₀ ≤ (exp (64*C)+|D₀|) * exp z := by
  rw [add_mul,←exp_add]
  have hw := mul_le_mul_of_nonneg_left hu (sq_nonneg (2*θ))
  have hh : |2*θ| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  refine add_le_add (exp_le_exp.mpr ?_) ((le_abs_self D₀).trans (le_mul_of_one_le_right
    (abs_nonneg _) (one_le_exp_iff.mpr (by rw [hz]; positivity))))
  rw [hz]
  linarith [mul_le_mul_of_nonneg_left hh hc]

theorem exp_dist {θ x y z u : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1) (hu : |y-z| ≤ u) :
    exp (θ*|x-y|) ≤ exp |u| * (exp (θ*(x-z)) + exp (-θ*(x-z))) := by
  have hh := abs_sub_le x z y
  rw [abs_sub_comm z y] at hh
  have hw : θ*|x-y| ≤ |u| + θ*|x-z| := by
    linarith [mul_le_mul_of_nonneg_left hh hθ,mul_le_of_le_one_left
      (abs_nonneg (y-z)) ht,le_abs_self u]
  refine (exp_le_exp.mpr hw).trans ?_
  rw [exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rcases le_total 0 (x-z) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,←neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

def centeredHit {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (x : ℕ) (i : ι) :=
  (vector P s L B t m x i:ℝ) - actualMean P s E L B t m i

include H hv hm hz Hf in
theorem Prescription.actual_exp (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool) (i : ι)
    {θ : ℝ} (h₀ : 0 ≤ θ) (hθ : θ ≤ width ι C σ B) :
    Moment (uniform (conditioned P s N (frozen L M) v))
      (fun x ↦ exp (θ*|centeredHit P s (conditioned P s N (frozen L M) v) L B t m x i|))
      (envelopeCost ι C σ B * exp (4*θ^2*((slopeCeiling P+F)*t))) := by
  have hc := H.scale.roots.pos
  have he : 1 < exp L := one_lt_exp_iff.mpr (by linarith [H.scale.length])
  have hu := (Hf.approx he ht.1 (hz.trans (cutAt_anti he ht.2))).upper i
  have ha := mul_nonneg (add_nonneg (zero_le_one.trans (one_le_ceiling P)) Hf.pos)
    (zero_le_one.trans ht.1)
  have hh (r : ℝ) (hr : |r| = θ) :=
    (H.centered_exp hv Hf.base hm hz ht.2 m i (hr.le.trans hθ)).weaken
      (scalar_exp_bound hc (hr.le.trans ((le_min_iff.mp hθ).1.trans (by norm_num)))
        ha hu (z := 4*θ^2*((slopeCeiling P+F)*t)) (by rw [←hr,sq_abs]))
  have h₁ := hh θ (abs_of_nonneg h₀)
  have h₂ := hh (-θ) ((abs_neg _).trans (abs_of_nonneg h₀))
  have h₃ := (h₁.add h₂).scale (exp_pos |centerCost ι C σ B|).le
  rw [←two_mul,←mul_assoc,←mul_assoc] at h₃
  refine h₃.mono (uniform_weight H.exists_cell) (fun _ ↦ (exp_pos _).le)
    (fun x ↦ exp_dist h₀ ((le_min_iff.mp hθ).1.trans (by norm_num))
      (H.mean_rate hv Hf.base hm hz ht.2 m i))

end
end
end PolynomialVisits.Valuations
