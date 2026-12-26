module

public import PolynomialVisits.ConditionScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Admissible prescriptions at the original arithmetic cutoff -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative
open scoped Classical Topology

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}

def frozen (L M : ℝ) := ⌊cutAt (exp L) M⌋₊.primesLE

def observed (L M B : ℝ) := primeBand (cutAt (exp L) M) (exp (L * B))

def band (L M u : ℝ) := primeBand (cutAt (exp L) M) (exp (L/u))

theorem mem_observed :
    p ∈ observed L M B ↔ p.Prime ∧ cutAt (exp L) M < p ∧ (p:ℝ) ≤ exp (L*B) :=
  mem_primeBand (rpow_nonneg (exp_pos _).le _) (exp_pos _).le

theorem mem_band :
    p ∈ band L M u₀ ↔ p.Prime ∧ cutAt (exp L) M < p ∧ (p:ℝ) ≤ exp (L/u₀) :=
  mem_primeBand (rpow_nonneg (exp_pos _).le _) (exp_pos _).le

theorem band_subset (hl : 0 ≤ L) (hb : 1 ≤ B) (hu : 1 ≤ u₀) :
    band L M u₀ ⊆ observed L M B := by
  intro p h
  obtain ⟨hp,hq,hr⟩ := mem_band.mp h
  exact mem_observed.mpr ⟨hp,hq,hr.trans (exp_le_exp.mpr
    ((div_le_self hl hu).trans (le_mul_of_one_le_right hl hb)))⟩

theorem band_anti (hl : 0 ≤ L) (hu : 0 < u₀) (hv : u₀ ≤ u₁) :
    band L M u₁ ⊆ band L M u₀ := by
  intro p h
  obtain ⟨hp,hq,hr⟩ := mem_band.mp h
  exact mem_band.mpr ⟨hp,hq,hr.trans (exp_le_exp.mpr (div_le_div_of_nonneg_left hl hu hv))⟩

theorem band_disjoint (L M u₀ : ℝ) : Disjoint (band L M u₀) (frozen L M) :=
  sdiff_disjoint

theorem Scale.freeze (h : Scale P C σ L K) (hn : exp (σ*L) ≤ (N:ℝ))
    (hm : 32 ≤ M) (hu : sieveThreshold C (σ/2000) ≤ 2*M^2)
    (hz : 3/2 ≤ cutAt (exp L) M)
    (hc : (cost (frozen L M) v : ℝ) ≤ exp (σ*L/100))
    (ha : ∀ p ∈ frozen L M, 0 < exactMass P s p (v p)) :
    Prescription P s (frozen L M) v N C σ L K (sieveParam L M) := by
  have hl : 0 < L := by linarith [h.length]
  have hℓ := zero_lt_one.trans_le h.log_length
  have ht := time_room hl hℓ hm hz
  have ht' : 0 < sieveParam L M := lt_min (exp_pos M) (div_pos hl hℓ)
  refine ⟨h,hn,hu.trans ht,min_le_right _ _,fun p hp ↦ (Nat.mem_primesLE.mp hp).2,?_,
    hc,prod_pos ha⟩
  intro p hp
  obtain ⟨hp',hp₀⟩ := Nat.mem_primesLE.mp hp
  have he := log_le_log (Nat.cast_pos.mpr hp₀.pos) (Nat.le_floor_iff
    (show 0 ≤ cutAt (exp L) M from (by unfold cutAt; positivity)) |>.mp hp')
  rw [log_cut] at he
  exact he.trans (div_le_div_of_nonneg_left hl.le ht' (min_le_left _ _))

theorem Prescription.condition (H : Prescription P s S v N C σ L K (sieveParam L M))
    (hm : 0 ≤ M) :
    |((conditioned P s N S v).card / ((sample P s N).card : ℝ)) / model P s S v - 1| ≤
      11 * exp (-(σ/4000 * min (M*exp M) L)) := by
  have he := H.relative
  have ha := H.admissible
  rw [div_sub_one ha.ne',abs_div,abs_of_pos ha]
  refine ((div_le_iff₀ ha).mpr he).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [show σ/4000 = σ/2000/2 by ring]
  exact condition_loss H.regime.length (zero_lt_one.trans_le H.scale.log_length) hm H.regime.rate.le

theorem Prescription.band_cell (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (hu : sieveThreshold C (σ/2000) ≤ u₀) (hl : u₀ ≤ 2*M^2) (hm : 32 ≤ M)
    (hz : 3/2 ≤ cutAt (exp L) M)
    (a : band L M u₀ → ι → ℕ) (ha : (bill a:ℝ) ≤ exp (σ*L/100)) :
    |afterLaw P s N (frozen L M) v (band L M u₀) a - distribution P s (band L M u₀) a| ≤
      44 * loss (σ/2000) u₀ * distribution P s (band L M u₀) a := by
  have ht := time_room H.regime.length (zero_lt_one.trans_le H.scale.log_length) hm hz
  exact (H.rescale hu (hl.trans ht)).conditional_cell (fun _ hp ↦ (mem_band.mp hp).1)
    (fun p hp ↦ (log_le_iff_le_exp (Nat.cast_pos.mpr (mem_band.mp hp).1.pos)).mpr
      (mem_band.mp hp).2.2) (band_disjoint _ _ _) a ha

end
end
end PolynomialVisits.Valuations
