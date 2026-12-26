module

public import PolynomialVisits.ArrayLaw
public import PolynomialVisits.CountingChoice
import Mathlib.Tactic.Linarith

/-! # Discrete-time Poisson counts on the coupled arithmetic sample -/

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

open MeasureTheory ProbabilityTheory

def active (W : Finset ℕ) (L t : ℝ) := univ.filter (fun p : W ↦ cutAt (exp L) t < (p.val:ℝ))

theorem active_mono (W : Finset ℕ) (hl : 0 < L) :
    Monotone (active W L) := by
  intro t u h p hp
  exact mem_filter.mpr ⟨mem_univ _, (cutAt_anti (one_lt_exp_iff.mpr hl) h).trans_lt
    (mem_filter.mp hp).2⟩

def tickRate {ι : Type*} (P : ι → ℤ[X]) (W : Finset ℕ) (L t : ℝ) (i : ι) :=
  ∑ p ∈ active W L t, hitRate P p i

omit [Fintype ι] in
theorem tickRate_eq (P : ι → ℤ[X]) (hl : 0 < L) (ht : t ≤ M) (i : ι) :
    tickRate P (observed L M B) L t i = modelRate (P i) (exp L) B t := by
  let W := observed L M B
  have he : W.filter (fun p : ℕ ↦ cutAt (exp L) t < (p:ℝ)) = observed L t B := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,hq⟩
      exact mem_observed.mpr ⟨(mem_observed.mp hp).1,hq,(mem_observed.mp hp).2.2⟩
    · intro hp
      exact ⟨(show p ∈ W from mem_observed.mpr ⟨(mem_observed.mp hp).1,
        (cutAt_anti (one_lt_exp_iff.mpr hl) ht).trans_lt (mem_observed.mp hp).2.1,
        (mem_observed.mp hp).2.2⟩),(mem_observed.mp hp).2.1⟩
  have hf := sum_attach W (fun p : ℕ ↦
    if cutAt (exp L) t < (p:ℝ) then primeRate (P i) p else 0)
  rw [←sum_filter (s := W),he,observed,Real.exp_mul] at hf
  rw [tickRate,active,sum_filter]
  exact hf

def ticks {ι : Type*} (L α : ℝ) (i : ι) (n : ℕ) (z : Space ι W) :=
  poissonAt L (n+α) z i

omit [Fintype ι] in
theorem ticks_eq (L α : ℝ) (i : ι) (n : ℕ) :
    ticks (W := W) L α i n =
      ∑ p ∈ active W L (n+α), (fun z : Space ι W ↦ z.2.2 p i) := by
  funext z
  rw [Finset.sum_apply,active,sum_filter]
  rfl

namespace WithCounts

variable (G : WithCounts R) (h : RootLimit P C)

include h in
theorem counts (hl : 0 < L) (α : ℝ) (m n : ℕ) :
    Counts G.measure (fun i j ↦ tickRate P W L (j+α) i) (ticks L α) m n := by
  let Z (i : ι) (p : W) (z : Space ι W) := z.2.2 p i
  let q (i : ι) (p : W) := hitRate P p i
  let U (i : ι) := Measure.pi (fun p : W ↦ poissonMeasure (q i p))
  have hr (i : ι) : HasLaw (fun z p ↦ Z i p z) (U i) G.measure :=
    (measurePreserving_eval U i).hasLaw.comp (G.by_coordinates h)
  have he (i : ι) (p : W) : HasLaw (Z i p) (poissonMeasure (q i p)) G.measure :=
    (measurePreserving_eval (fun p : W ↦ poissonMeasure (q i p)) p).hasLaw.comp (hr i)
  have hi (i : ι) : iIndepFun (Z i) G.measure := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (he i p).aemeasurable)).mpr
    simp_rw [fun p ↦ (he i p).map_eq]
    exact (hr i).map_eq
  have hc : iIndepFun (fun i z p ↦ Z i p z) G.measure := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hr i).aemeasurable)).mpr
    simp_rw [fun i ↦ (hr i).map_eq]
    exact (G.by_coordinates h).map_eq
  have ht : Monotone (fun j : ℕ ↦ active W L (j+α)) := fun i j hij ↦
    active_mono W hl (add_le_add_left (Nat.cast_le.mpr hij) α)
  have hg := counts_of_array (fun i p ↦ Measurable.of_discrete) he hi hc _ ht m n
  have hN : ticks (ι := ι) (W := W) L α =
      fun i (j : ℕ) ↦ ∑ p ∈ active W L (j+α), Z i p := by
    funext i j
    exact ticks_eq L α i j
  rw [hN]
  exact hg

end WithCounts

end
end
end PolynomialVisits.Valuations
