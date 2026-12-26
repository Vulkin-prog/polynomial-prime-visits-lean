module

public import PolynomialVisits.EmpiricalDistribution
public import PolynomialVisits.EntropyTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The entropy theorem on finite samples, conditional only on the arithmetic maximum-atom estimate -/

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

def EntropyOn {Y : Type*} (p q : ℕ → Y → ℝ) (S : Finset ℕ) (Q : ℝ) :=
  (∀ j ∈ S, FiniteKL (p j) (q j)) ∧
  (∑ j ∈ S, TV (p j) (q j)^2 ≤ ∑ j ∈ S, KL (p j) (q j)) ∧
  (∑ j ∈ S, KL (p j) (q j) ≤ Q) ∧
  ∀ ε : ℝ, 0 < ε → ((S.filter (fun j ↦ ε < TV (p j) (q j))).card:ℝ) ≤ Q/ε^2

theorem EntropyOn.congr {Y : Type*} {p q p' : ℕ → Y → ℝ} {Q : ℝ} (h : EntropyOn p q S Q)
    (he : ∀ j ∈ S, p j = p' j) : EntropyOn p' q S Q := by
  have ht := sum_congr rfl fun j hj ↦ congrArg (fun r ↦ TV r (q j)^2) (he j hj)
  have hk := sum_congr rfl fun j hj ↦ congrArg (fun r ↦ KL r (q j)) (he j hj)
  refine ⟨fun j hj ↦ (he j hj) ▸ h.1 j hj,ht.ge.trans (h.2.1.trans hk.le),
    hk.ge.trans h.2.2.1,fun ε hε ↦ ?_⟩
  have hf : S.filter (fun j ↦ ε < TV (p j) (q j)) =
      S.filter (fun j ↦ ε < TV (p' j) (q j)) := by
    refine filter_congr fun j hj ↦ ?_
    rw [he j hj]
  rw [←hf]
  exact h.2.2.2 ε hε

theorem arithmetic_fourth_time {j : ℕ} {u : (ι → ℕ) → ℝ} {z : ι → ℝ} {Q : ℝ}
    (h : Fourth u z (j+α) Q) (hj : 1 ≤ j) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Fourth u z j (4*|Q|) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  intro T
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+α) (by linarith : (j:ℝ)+α ≤ 2*j) 2
  exact (h T).trans ((mul_le_mul (le_abs_self Q) he (sq_nonneg _) (abs_nonneg _)).trans_eq (by ring))

def entropyCost (P : ι → ℤ[X]) (C σ B F A U : ℝ) (a₀ h₀ : ℕ) :=
  entropyBound (Fintype.card ι) h₀ a₀ (momentCost ι C σ B) (1/8)
    (slopeCeiling P + (F + slopeCeiling P)) (shiftCost ι C σ B A)
    U (centerCost ι C σ B) (4*|actualFourth P C σ B F|)

def gridFreq (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (j : ℕ) := frequency P s E L B (j+α) m

def gridMean (P : ι → ℤ[X]) (s : ι → ℤ) (E : Finset ℕ) (L B α : ℝ)
    (m : ι → Bool) (j : ℕ) := meanRate P s E L B (j+α) m

include H hv hm hz hd ha hr Hf hα hα' hn in
theorem Prescription.entropy_of_peak {U : ℝ} (m : ι → Bool) (hs : 16 ≤ a₀)
    (ht : 2 * (F + slopeCeiling P) ≤ a₀) (hh : 1 + 3 * (F + slopeCeiling P) ≤ h₀)
    (hl : 8 * momentCost ι C σ B ≤ a₀)
    (hj : S ⊆ Icc 1 n₀) (hw : ∀ j ∈ S, relevant d A L (j+α))
    (hU : ∀ j ∈ S, ∀ x,
      gridFreq P s (conditioned P s N (frozen L M) v) L B α m j x * (√(j:ℝ))^Fintype.card ι ≤ U) :
    EntropyOn (gridFreq P s (conditioned P s N (frozen L M) v) L B α m)
      (fun j ↦ poissonWeight (gridMean P s (conditioned P s N (frozen L M) v) L B α m j))
      S (entropyCost P C σ B F A U a₀ h₀) := by
  let E := conditioned P s N (frozen L M) v
  obtain ⟨R,⟨G⟩⟩ := H.construct B
  have he : 0 < L := by linarith [H.scale.length]
  have hx := H.observations G hz Hf hα hα' hn le_rfl hj
  have hg := H.joint G hv hm hz hd ha hr Hf hα hα' hn m hs ht hh
    (core_range (a := a₀) (d := d) (A := A) (L := L) (α := α) hj)
    (fun _ h ↦ (mem_filter.mp h).2.2)
  have hy (j : ℕ) (h : j ∈ S) : (j:ℝ)+α ∈ Set.Icc (1:ℝ) M :=
    ⟨le_add_of_le_of_nonneg (by exact_mod_cast (mem_Icc.mp (hj h)).1) hα,
     (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp (hj h)).2) _).trans hn⟩
  let Z := shiftedZ (W := observed L M B) P s L α m
  have hf (j : ℕ) (h : j ∈ S) : lawGrid G.measure (Z j) = gridFreq P s E L B α m j :=
    G.lawGrid_eq he (hy j h).2 m
  have hb₀ : (16:ℝ) ≤ a₀ := by exact_mod_cast hs
  refine EntropyOn.congr (p := fun j ↦ lawGrid G.measure (Z j)) ?_ hf
  refine hg.model.entropy_theorem hg.rates hj hg.radius hg.small (by linarith)
    hg.pos (fun j h i ↦ (hx.linear j h).upper i) hx.meas
    (fun _ _ ↦ Measurable.of_discrete) hg.nonneg hg.moment hg.measU
    (H.matched_sum G hv Hf.base hm hz hd ha hr hα m
      (fun j h ↦ ⟨(hy j h).1,(hy j h).2,hw j h⟩)) (by linarith) ?_ ?_ ?_ ?_
  · intro j h
    rw [hf j h]
    exact frequency_matched P s H.exists_cell L B (j+α) m
  · intro j h
    rw [hf j h]
    exact arithmetic_fourth_time (H.frequency_fourth hv hm hz Hf (hy j h) m)
      (mem_Icc.mp (hj h)).1 hα hα'
  · intro j h
    rw [hf j h]
    exact hU j h
  · intro j h i
    exact H.mean_rate hv Hf.base hm hz (hy j h).2 m i

end
end
end PolynomialVisits.Valuations
