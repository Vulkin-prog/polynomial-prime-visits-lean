module

public import PolynomialVisits.LongDiscrepancy
public import PolynomialVisits.LocalRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation from the first two valuation cells -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative
open scoped Topology NNReal

/-- Neither the even higher prime powers nor their signs enter the cancellation argument. -/
structure SignedTest (g : ℕ → ℝ) : Prop where
  bound : ∀ k, |g k| ≤ 1
  zero : g 0 = 1
  one : g 1 = -1

variable {g : ℕ → ℝ} {C : ℝ} {p : ℕ} {P : Unit → ℤ[X]} {s : Unit → ℤ}

def signedFactor (P : Unit → ℤ[X]) (s : Unit → ℤ) (p : ℕ) (g : ℕ → ℝ) :=
  ∑' u : Unit → ℕ, exactMass P s p u * g (u ())

theorem RootLimit.signed_law (H : RootLimit P C) (hp : p.Prime) (hg : SignedTest g)
    (s : Unit → ℤ) :
    HasSum (fun u ↦ exactMass P s p u * g (u ())) (signedFactor P s p g) := by
  refine Summable.hasSum (Summable.of_norm_bounded (H.exact_law hp s).summable ?_)
  intro u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exact_nonneg hp P s u)]
  exact mul_le_of_le_one_right (exact_nonneg hp P s u) (hg.bound _)

theorem RootLimit.signed_bound (H : RootLimit P C) (hp : p.Prime) (hg : SignedTest g)
    (s : Unit → ℤ) :
    |signedFactor P s p g| ≤ exp (-2*(hitRate P p ():ℝ) + (2*C+2*C^2)/(p:ℝ)^2) := by
  have hn := exact_nonneg hp P s
  have hw := H.exact_law hp s
  have hh := H.signed_law hp hg s
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hz : 2 * exactMass P s p 0 ≤ 1 + signedFactor P s p g := by
    have h := (hw.add hh).summable.sum_le_tsum {0} (fun u _ ↦ show
        0 ≤ exactMass P s p u + exactMass P s p u * g (u ()) from by
          nlinarith [(abs_le.mp (hg.bound (u ()))).1,hn u])
    rw [(hw.add hh).tsum_eq,sum_singleton] at h
    simpa [hg.zero,two_mul] using h
  have ho : 2 * exactMass P s p (firstHit ()) ≤ 1 - signedFactor P s p g := by
    have h := (hw.sub hh).summable.sum_le_tsum {firstHit ()} (fun u _ ↦ show
        0 ≤ exactMass P s p u - exactMass P s p u * g (u ()) from by
          nlinarith [(abs_le.mp (hg.bound (u ()))).2,hn u])
    rw [(hw.sub hh).tsum_eq,sum_singleton] at h
    simpa [firstHit,hg.one,two_mul] using h
  have ht := H.single_lower hp (s := s) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) ()
  have he : 1 - (hitRate P p ():ℝ) ≤ exactMass P s p 0 := by
    simpa [hitTotal] using empty_lower hp P s
  have hC := H.pos
  have hc := pow_le_pow_left₀ (NNReal.coe_nonneg _) (H.hit_le hp s ()) 2
  rw [div_pow] at hc
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_div,mul_div_assoc,mul_div_assoc,abs_le]
  constructor
  · linarith [sq_nonneg ((hitRate P p ():ℝ)-1),show 0 ≤ C/(p:ℝ)^2 by positivity]
  linarith [show 0 ≤ C^2/(p:ℝ)^2 by positivity]

end Valuations

end
end
end PolynomialVisits
