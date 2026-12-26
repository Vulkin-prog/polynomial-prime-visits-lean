module

public import PolynomialVisits.ArithmeticSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One common coupling and Poisson approximation for all real times -/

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

include H in
theorem Prescription.real_law (ht : t ≤ M) :
    HasLaw (poissonAt (ι := ι) L t)
      (Measure.pi (fun i ↦ poissonMeasure (modelRate (P i) (exp L) B t))) G₀.measure := by
  have hw := H.counts G₀ (α := t) (n₀ := 0) (by simpa) 0
  have h₀ : 0 ∈ Icc (0:ℕ) 0 := by simp
  have he (i : ι) : HasLaw (fun z ↦ poissonAt L t z i)
      (poissonMeasure (modelRate (P i) (exp L) B t)) G₀.measure := by
    have hg : ticks (ι := ι) (W := observed L M B) L t i 0 = fun z ↦ poissonAt L t z i := by
      funext z
      simp [ticks]
    simpa [hg,ratesAt] using hw.law i 0 h₀
  have hi : iIndepFun (fun (i : ι) (z : Space ι (observed L M B)) ↦ poissonAt L t z i)
      G₀.measure := by
    have hh := (hw.coords _ _ h₀ h₀ le_rfl).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    simpa [Function.comp_def,ticks] using hh
  have hh := hi.map_fun_eq_pi_map (fun i ↦ (he i).aemeasurable)
  simp_rw [fun i ↦ (he i).map_eq] at hh
  exact ⟨Measurable.of_discrete.aemeasurable,hh⟩

def goodTime {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (A L t : ℝ) :=
  L^2 ≤ cutAt (exp L) t ∨ ∃ d : ℕ, Carrier P s d ∧ log d ≤ A

/-- A common probability space for Lemma 5.1. The error concerns the union over
all conventions for retaining or suppressing repeated prime factors. -/
structure Approximation (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ)
    (L M B A c Q F D : ℝ) {R : Matched P s E (observed L M B)} (G : WithCounts R) : Prop where
  sample : ∀ H : ℕ → Prop, G.measure.real {z | H z.1.1} =
    average E (fun n ↦ flag (H n))
  process : ∀ t ≤ M, HasLaw (poissonAt (ι := ι) L t)
    (Measure.pi (fun i ↦ poissonMeasure (modelRate (P i) (exp L) B t))) G.measure
  increments : ∀ (n : ℕ) (u w : Fin n → ℝ), (Pairwise fun i j ↦ w i ≤ u j ∨ w j ≤ u i) →
    iIndepFun (fun i (z : Space ι (observed L M B)) ↦
      poissonAt L (w i) z - poissonAt L (u i) z) G.measure
  rates : ∀ t ∈ Set.Icc (1:ℝ) M,
    LinearRange (multiplicity P) (fun i ↦ modelRate (P i) (exp L) B t) t (slopeCeiling P) F
  shiftlaw : ∀ (m : ι → Bool) (x : ι → ℤ), G.measure.real {z | shift P s L M m z = x} ≤
    Q * loss c (radius x)
  large : ∀ t ∈ Set.Icc (1:ℝ) M, L^2 ≤ cutAt (exp L) t →
    G.measure.real {z | missed P s L M t z} ≤ Q * (normalLoss c t + 1/L)
  shifterr : ∀ (α : ℝ) (S : Finset ℕ), 0 ≤ α →
    (∀ j ∈ S, 1 ≤ j + α ∧ (j:ℝ) + α ≤ M ∧ goodTime P s A L (j+α)) →
    ∑ j ∈ S, √(G.measure.real {z | missed P s L M (j+α) z}) ≤ D

def approximationCost (ι : Type*) [Fintype ι] (C σ B A : ℝ) :=
  max (mismatchCost ι C σ B) (issueCost ι C A)

variable {D₀ H₀ : ℝ}

include hv hz ha in
theorem Calibrated.approximation (hc : Calibrated P s v N K σ B L M C A F) (D₀ : ℝ) :
    Approximation P s (conditioned P s N (frozen L M) v) L M B D₀ (tailRate ι σ B)
      (approximationCost ι C σ B (max A D₀)) F (shiftCost ι C σ B (max A D₀)) G₀ := by
  let A' := max A D₀
  have ha' : 0 ≤ A' := ha.trans (le_max_left ..)
  have hl : 1 ≤ L := by linarith [hc.sample.scale.length]
  have hl₀ := zero_lt_one.trans_le hl
  have he := one_lt_exp_iff.mpr hl₀
  have hw : ∃ d : ℕ, Carrier P s d ∧ log d ≤ A' * L ∧
      ∀ t, goodTime P s D₀ L t → relevant d A' L t := by
    by_cases h : ∃ d : ℕ, Carrier P s d ∧ log d ≤ D₀
    · obtain ⟨d,h₁,h₂⟩ := h
      have hh := h₂.trans (le_max_right A _)
      exact ⟨d,h₁,hh.trans (le_mul_of_one_le_right ha' hl),fun _ _ ↦ Or.inr hh⟩
    obtain ⟨d,h₁,h₂⟩ := hc.carrier
    exact ⟨d,h₁,h₂.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hl₀.le),
      fun _ hh ↦ Or.inl (Or.resolve_right hh h)⟩
  obtain ⟨d,h₁,h₂,h₃⟩ := hw
  refine ⟨fun U ↦ (G₀.sample_prob U).trans (uniform_prob ..),
    fun _ ht ↦ hc.sample.real_law G₀ ht,
    fun _ u w hh ↦ G₀.independent_increments hc.sample.scale.roots hl₀ u w hh,
    fun _ ht ↦ hc.rates.approx he ht.1 (hz.trans (cutAt_anti he ht.2)),?_,?_,?_⟩
  · intro m x
    rw [G₀.real_prob]
    refine (hc.sample.shiftlaw G₀ hv hc.rates.base hc.size hz m x).trans
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact le_trans (by linarith [mismatchCost_ge ι C σ B]) (le_max_left ..)
  · intro t ht hj
    rw [G₀.real_prob,mul_add]
    refine (hc.sample.missed_large G₀ hv hc.rates.base hc.size hz h₁ h₂ ht.1 ht.2 hj).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (normalLoss_pos ..).le)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · intro α S hα hS
    simp_rw [G₀.real_prob]
    exact hc.sample.shifterr G₀ hv hc.rates.base hc.size hz h₁ ha' h₂ hα
      (fun j hj ↦ ⟨(hS j hj).1,(hS j hj).2.1,h₃ _ (hS j hj).2.2⟩)

/-- Lemma 5.1 for one integer, with any fixed log bound D₀ for exceptional primes.
In particular, bounded resultants permit keeping the entire time grid. -/
theorem poisson_approximation [o : LinearOrder ι] (hP : Family P) (hH : 0 ≤ H₀)
    (hσ : 0 < σ) (hB : 1 ≤ B) (D₀ : ℝ) :
    ∃ (c Q F D T : ℝ), 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H₀ σ B L M → T ≤ M →
      ∃ (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
        (G : WithCounts R),
        Approximation P s (conditioned P s N (frozen L M) v) L M B D₀ c Q F D G := by
  obtain ⟨C,A,F,K,T,ha,hu⟩ := uniform_setting hP hH hσ hB
  refine ⟨tailRate ι σ B,approximationCost ι C σ B (max A D₀),F,shiftCost ι C σ B (max A D₀),
    T,tailRate_pos ι hσ hB,?_⟩
  filter_upwards [hu] with L hl
  intro s v N M H hm
  have hc := hl H hm
  obtain ⟨R,⟨G⟩⟩ := hc.sample.construct B
  exact ⟨R,G,hc.approximation G H.bounded H.cutoff ha D₀⟩

end
end
end PolynomialVisits.Valuations
