module

public import PolynomialVisits.ArithmeticExponential
public import PolynomialVisits.QuadraticTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform moment and deviation bounds in Euclidean norm -/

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

def fluctuation (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B t : ℝ)
    (m : ι → Bool) (x : ℕ) := euclid (centeredHit P s E L B t m x)

def centerWidth (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  width ι C σ B / ((Fintype.card ι : ℝ) + 1)

def centerVar (P : ι → ℤ[X]) (F : ℝ) :=
  4 * ((Fintype.card ι:ℝ) + 1)^2 * (slopeCeiling P + F)

def centerFactor (ι : Type*) [Fintype ι] (C σ B : ℝ) :=
  1 + Fintype.card ι * envelopeCost ι C σ B

def actualFourth (P : ι → ℤ[X]) (C σ B F : ℝ) :=
  powerCost 4 (centerWidth ι C σ B) *
    (centerFactor ι C σ B * exp (centerVar P F * centerWidth ι C σ B ^ 2))

include H hv hm hz Hf in
theorem Prescription.actual_concentration (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool) :
    Quadratic (uniform (conditioned P s N (frozen L M) v))
      (fluctuation P s (conditioned P s N (frozen L M) v) L B t m)
      t (centerWidth ι C σ B) (centerVar P F) (centerFactor ι C σ B) := by
  let E := conditioned P s N (frozen L M) v
  let r : ℝ := Fintype.card ι
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hu : 0 < r+1 := by positivity
  have he := envelopeCost_pos ι C σ B
  have hw := width_pos ι H.scale.roots.pos H.scale.positive Hf.base
  have ha := add_nonneg (zero_le_one.trans (one_le_ceiling P)) Hf.pos
  have hb : 0 ≤ centerVar P F := mul_nonneg (by positivity) ha
  have hp := H.exists_cell
  refine ⟨uniform_weight hp,fun _ ↦ euclid_nonneg _,ht.1,div_pos hw hu,hb,
    by unfold centerFactor; positivity,?_⟩
  intro θ hθ hθ'
  have hg := (le_div_iff₀ hu).mp hθ'
  have h₀ := mul_nonneg hθ hu.le
  have hq := Moment.euclidean (X := centeredHit P s E L B t m)
    (uniform_sum hp) (uniform_nonneg _) h₀ (H.actual_exp hv hm hz Hf ht m · h₀ hg)
  have heq : 4*(θ*(r+1))^2*((slopeCeiling P+F)*t) = centerVar P F * θ^2 * t := by
    unfold centerVar r
    ring
  change Moment (uniform E) (fun x ↦ exp (θ * (r+1)/(r+1) * fluctuation P s E L B t m x))
    (1+r*(envelopeCost ι C σ B * exp (4*(θ*(r+1))^2*((slopeCeiling P+F)*t)))) at hq
  rw [mul_div_cancel_right₀ _ hu.ne',heq] at hq
  refine hq.weaken ?_
  unfold centerFactor
  rw [add_mul,one_mul,mul_assoc _ (envelopeCost ..)]
  exact add_le_add (one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hb (sq_nonneg _))
    (zero_le_one.trans ht.1))) le_rfl

include H hv hm hz Hf in
theorem Prescription.actualmom (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool) :
    average (conditioned P s N (frozen L M) v)
      (fun x ↦ (fluctuation P s (conditioned P s N (frozen L M) v) L B t m x)^4) ≤
      actualFourth P C σ B F*t^2 := by
  have h := H.actual_concentration hv hm hz Hf ht m
  rw [Relative.average,sum_div]
  refine (sum_le_sum (fun x hx ↦ ?_)).trans (h.fourth.finite h.weight
    (fun x ↦ pow_nonneg (h.nonneg x) _) (conditioned P s N (frozen L M) v))
  rw [uniform,flag,ite_eq_left hx,div_mul_eq_mul_div,one_mul]

include H hv hm hz Hf in
theorem Prescription.actualmean (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool) (i : ι) :
    |actualMean P s (conditioned P s N (frozen L M) v) L B t m i - multiplicity P i * t| ≤
      centerCost ι C σ B + F := by
  have he : 1 < exp L := one_lt_exp_iff.mpr (by linarith [H.scale.length])
  have hg := Hf.approx he ht.1 (hz.trans (cutAt_anti he ht.2))
  exact (abs_sub_le ..).trans (add_le_add (H.mean_rate hv Hf.base hm hz ht.2 m i) (hg.close i))

include H hv hm hz Hf in
theorem Prescription.actualtail (ht : t ∈ Set.Icc (1:ℝ) M) (m : ι → Bool)
    {y : ℝ} (hy : 0 ≤ y) :
    average (conditioned P s N (frozen L M) v)
      (fun x ↦ flag (y ≤ fluctuation P s (conditioned P s N (frozen L M) v) L B t m x)) ≤
      centerFactor ι C σ B * exp (-(bernstein (centerWidth ι C σ B) (centerVar P F)/2 *
        min (y^2/t) y)) := by
  rw [←uniform_prob]
  exact (H.actual_concentration hv hm hz Hf ht m).tail hy

/-- Mean, moment and tail estimates from §3, uniform in the translations even
without pairwise coprimality, provided the values satisfy the size bound.
The exponent interpolates between quadratic and linear decay. -/
theorem actual_moments (hP : Family P) (hs : 0 < σ) (hb : 1 ≤ B) :
    ∃ (T U w V Q : ℝ), 0 < w ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s : ι → ℤ} {v : ℕ → ι → ℕ} {N : ℕ} {M : ℝ} (m : ι → Bool),
      exp (σ*L) ≤ (N:ℝ) → T ≤ M → 3/2 ≤ cutAt (exp L) M →
      (cost (frozen L M) v:ℝ) ≤ exp (σ*L/100) →
      (∀ p ∈ frozen L M, 0 < exactMass P s p (v p)) →
      BoundedValues P s (conditioned P s N (frozen L M) v) L B →
      ∀ t ∈ Set.Icc (1:ℝ) M,
        (∀ i, |actualMean P s (conditioned P s N (frozen L M) v) L B t m i -
          multiplicity P i * t| ≤ U) ∧
        Quadratic (uniform (conditioned P s N (frozen L M) v))
          (fluctuation P s (conditioned P s N (frozen L M) v) L B t m) t w V Q := by
  obtain ⟨C,K,hu⟩ := scale_eventually hP hs
  obtain ⟨F,hF⟩ := hP.rates hb
  obtain ⟨l,hl⟩ := hu.exists
  refine ⟨startTime C σ,centerCost ι C σ B + F,centerWidth ι C σ B,centerVar P F,
    centerFactor ι C σ B,div_pos (width_pos ι hl.roots.pos hs hb) (by positivity),?_⟩
  filter_upwards [hu] with L hL
  intro s v N M m hn hm hz hc ha hv t ht
  obtain ⟨hm,he⟩ := max_le_iff.mp hm
  have H := hL.freeze hn hm (by nlinarith) hz hc ha
  exact ⟨H.actualmean hv hm hz hF ht m,H.actual_concentration hv hm hz hF ht m⟩

end
end
end PolynomialVisits.Valuations
