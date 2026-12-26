module

public import PolynomialVisits.DiscrepancyMoments
public import PolynomialVisits.GridMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Empty and single-root cells without any simple-root hypothesis -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology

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

def separated {ι : Type*} (P : ι → ℤ[X]) (s : ι → ℤ) (p : ℕ) :=
  ∀ (z : ℕ) (i j : ι), (p:ℤ) ∣ value P s z i → (p:ℤ) ∣ value P s z j → i = j

def firstHit {ι : Type*} (i : ι) (j : ι) : ℕ := if j = i then 1 else 0

def hitRate {ι : Type*} (P : ι → ℤ[X]) (p : ℕ) (i : ι) := primeRate (P i) p

def hitTotal (P : ι → ℤ[X]) (p : ℕ) : ℝ := ∑ i, (hitRate P p i:ℝ)

theorem high_firstHit (i : ι) : high (firstHit i) = 1 := by
  apply le_antisymm
  · exact Finset.sup_le (fun j _ ↦ by unfold firstHit; split <;> decide)
  simpa [firstHit] using le_high (firstHit i) i

omit [Fintype ι] in
theorem hit_period (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ) (i : ι) :
    Period p (fun z ↦ flag ((p:ℤ) ∣ value P s z i)) :=
  ⟨hp.pos,fun _ ↦ (flag_bounds _).1,fun _ _ h ↦ congrArg flag
    (propext (value_classes hp.pos h i))⟩

omit [Fintype ι] in
theorem rate_density (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ) (i : ι) :
    density p (fun z ↦ flag ((p:ℤ) ∣ value P s z i)) = hitRate P p i := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : ∑ z ∈ range p, flag ((p:ℤ) ∣ value P s z i) =
      (congruenceRoots (P i) (s i) p).card := by
    rw [congruenceRoots,←sum_boole]
    exact sum_congr rfl fun z _ ↦ by unfold flag value; split_ifs <;> rfl
  rw [density,he,congruenceRoots_card]
  simp [hitRate,primeRate]

omit [Fintype ι] in
theorem RootLimit.hit_le (H : RootLimit P C) (hp : p.Prime) (s : ι → ℤ) (i : ι) :
    (hitRate P p i:ℝ) ≤ C/p := by
  have he := H.bound s hp (show 0 < (1:ℕ) by decide)
  rw [upperMass,pow_one,pow_one] at he
  rw [←rate_density hp P s]
  apply le_trans _ he
  unfold density
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg _)
  by_cases h : (p:ℤ) ∣ value P s z i
  · have hh : AtLeast P s p 1 z := ⟨i,by rwa [pow_one]⟩
    simp [flag,h,hh]
  rw [flag,ite_eq_right h]
  exact (flag_bounds _).1

theorem RootLimit.total_le (H : RootLimit P C) (hp : p.Prime) :
    hitTotal P p ≤ Fintype.card ι * C / p := by
  have he := sum_le_sum (s := univ) (fun i _ ↦ H.hit_le hp 0 i)
  simpa only [hitTotal,sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc] using he

theorem empty_lower (hp : p.Prime) (P : ι → ℤ[X]) (s : ι → ℤ) :
    1 - hitTotal P p ≤ exactMass P s p 0 := by
  rw [exact_zero P s hp.pos]
  apply sub_le_sub_left
  rw [upperMass,pow_one,hitTotal]
  simp_rw [←rate_density hp P s,density]
  rw [←sum_div,sum_comm (s := univ)]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun z _ ↦ ?_)) (Nat.cast_nonneg _)
  by_cases h : AtLeast P s p 1 z
  · rw [flag,ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    rw [pow_one] at hi
    refine le_trans ?_ (single_le_sum (fun i _ ↦ (flag_bounds _).1) (mem_univ i))
    simp [flag,hi]
  rw [flag,ite_eq_right h]
  exact sum_nonneg fun _ _ ↦ (flag_bounds _).1

omit [Fintype ι] in
theorem single_hit (hs : separated P s p) (hz : (p:ℤ) ∣ value P s z i)
    (he : ¬AtLeast P s p 2 z) : Cell P s p (firstHit i) z := by
  intro j
  by_cases h : j = i
  · subst j
    have hh : ¬(p:ℤ)^2 ∣ value P s z i := fun h ↦ he ⟨i,h⟩
    simpa [firstHit] using And.intro hz hh
  have hh : ¬(p:ℤ) ∣ value P s z j := fun hj ↦ h (hs z j i hj hz)
  simp [firstHit,h,hh]

theorem RootLimit.single_lower (H : RootLimit P C) (hp : p.Prime)
    (hs : separated P s p) (i : ι) :
    (hitRate P p i:ℝ) - C/p^2 ≤ exactMass P s p (firstHit i) := by
  have he := H.bound s hp (show 0 < (2:ℕ) by decide)
  refine (sub_le_sub_left he _).trans ?_
  rw [sub_le_iff_le_add,←rate_density hp P s i,
    ←density_multiple (hit_period hp P s i) (pow_pos hp.pos 2)
      (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)),
    exactMass,high_firstHit,upperMass]
  unfold density
  rw [←add_div,←sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun z _ ↦ ?_)) (by positivity)
  have he := (flag_bounds (Cell P s p (firstHit i) z)).1
  have ha := (flag_bounds (AtLeast P s p 2 z)).1
  by_cases hz : (p:ℤ) ∣ value P s z i
  · rw [flag,ite_eq_left hz]
    by_cases h : AtLeast P s p 2 z
    · exact le_add_of_nonneg_of_le he (by simp [flag,h])
    exact le_add_of_le_of_nonneg (by simp [flag,single_hit hs hz h]) ha
  rw [flag,ite_eq_right hz]
  exact add_nonneg he ha

end
end
end PolynomialVisits.Valuations
