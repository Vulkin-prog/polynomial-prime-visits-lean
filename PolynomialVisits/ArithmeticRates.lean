module

public import PolynomialVisits.CutoffRates
public import PolynomialVisits.CharlierKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson rates of the polynomial counts, including translated grids -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

open Polynomial

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {X B D t s : ℝ} {M L h j : ℕ}

structure Family {ι : Type*} (P : ι → ℤ[X]) : Prop where
  degree : ∀ i, 0 < (P i).natDegree
  separable : ∀ i, ((P i).map (Int.castRingHom ℚ)).Separable

def multiplicity {ι : Type*} (P : ι → ℤ[X]) (i : ι) : ℝ := factorCount (P i)

def slopeCeiling (P : ι → ℤ[X]) : ℝ := 1 + ∑ i, multiplicity P i

def ratesAt {ι : Type*} (P : ι → ℤ[X]) (X B s : ℝ) (i : ι) (j : ℕ) :=
  modelRate (P i) X B (j + s)

theorem one_le_ceiling (P : ι → ℤ[X]) : 1 ≤ slopeCeiling P :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

theorem le_ceiling (P : ι → ℤ[X]) (i : ι) : multiplicity P i ≤ slopeCeiling P :=
  (single_le_sum (f := multiplicity P) (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

omit [Fintype ι] in
theorem Family.positive (H : Family P) (i : ι) : 1 ≤ multiplicity P i := by
  unfold multiplicity
  exact_mod_cast factorCount_pos (H.degree i)

structure RateError (P : ι → ℤ[X]) (B D : ℝ) : Prop where
  base : 1 ≤ B
  family : Family P
  pos : 0 ≤ D
  approx : ∀ {X t : ℝ}, 1 < X → 1 ≤ t → 3/2 ≤ cutAt X t →
    LinearRange (multiplicity P) (fun i ↦ modelRate (P i) X B t) t (slopeCeiling P) D

theorem Family.rates (H : Family P) (hB : 1 ≤ B) : ∃ D, RateError P B D := by
  choose c hc h using fun i ↦ modelRate_affine (H.separable i) hB
  refine ⟨∑ i, c i,hB,H,sum_nonneg (fun i _ ↦ hc i),fun {X t} hX ht hz ↦
    ⟨ht,sum_nonneg (fun i _ ↦ hc i),H.positive,le_ceiling _,fun i ↦ ?_⟩⟩
  exact (h i hX (zero_le_one.trans ht) hz).trans (single_le_sum (f := c)
    (fun i _ ↦ hc i) (mem_univ _))

theorem RateError.on_grid (H : RateError P B D) (hX : 1 < X) (hs : 0 ≤ s)
    (hu : s ≤ 1) (hj : 1 ≤ j) (hz : 3/2 ≤ cutAt X (j+s)) :
    LinearRange (multiplicity P) (fun i ↦ ratesAt P X B s i j) j
      (slopeCeiling P) (D + slopeCeiling P) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have ht := H.approx hX (show 1 ≤ (j:ℝ)+s by linarith) hz
  have h₀ := zero_le_one.trans (one_le_ceiling P)
  refine ⟨hj',add_nonneg H.pos h₀,ht.slope,ht.bound,fun i ↦ ?_⟩
  have hp := zero_le_one.trans (ht.slope i)
  have he := abs_le.mp (ht.close i)
  rw [ratesAt,abs_le]
  constructor <;> linarith [mul_nonneg hp hs,mul_le_of_le_one_right hp hu,ht.bound i]

theorem RateError.stride (H : RateError P B D) (hX : 1 < X) (hs : 0 ≤ s)
    (hu : s ≤ 1) (hz : 3/2 ≤ cutAt X (M+s)) (hl : 1 ≤ L)
    (hb : 2 * (D + slopeCeiling P) ≤ L) (hh : 1 + 3 * (D + slopeCeiling P) ≤ h) :
    Rates (fun i j ↦ (ratesAt P X B s i j:ℝ)) L M h := by
  have he (j) (hj : j ∈ Icc L M) :=
    H.on_grid hX hs hu (hl.trans (mem_Icc.mp hj).1)
      (hz.trans (cutAt_anti hX (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp hj).2) _)))
  refine Rates.of_affine (multiplicity P) H.family.positive
    (add_nonneg H.pos (zero_le_one.trans (one_le_ceiling P))) hh hl ?_ ?_
    (fun i j hj ↦ (he j hj).close i)
  · intro i j hj
    have hu' := he j hj
    have hl' := hu'.lower (hb.trans (Nat.cast_le.mpr (mem_Icc.mp hj).1)) i
    exact lt_of_lt_of_le (by linarith [hu'.start]) hl'
  · intro a i j _ hij _
    exact NNReal.coe_le_coe.mpr (modelRate_mono _ hX B (add_le_add_left (Nat.cast_le.mpr hij) _))

end
end
end PolynomialVisits
