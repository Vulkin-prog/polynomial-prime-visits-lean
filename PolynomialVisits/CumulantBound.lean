module

public import PolynomialVisits.LogTransform
public import PolynomialVisits.CoordinateTransfer
public import PolynomialVisits.ArithmeticRates
public import PolynomialVisits.MomentVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the joint cumulant with the moments of single coordinates -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Valuations
open Filter Polynomial Relative Matching
open scoped NNReal Topology
variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k n : ℕ} {u : ι → ℕ} {S T W : Finset ℕ}
  {C L t M B a r q w ρ R δ : ℝ} {m : ι → Bool} {θ : ι → ℝ}

variable {A u₀ σ c : ℝ} {d N K p₀ : ℕ}

variable {E : Finset ℕ} {v : ℕ → ι → ℕ} {z : ℕ}
  {e b : T → ℕ} (hp : ∀ p ∈ T, p.Prime)

variable {F U y : ℝ} (H : RootLimit P C) (hf : RateError P B F)
  (hI : Inside L t m θ R δ)

include H in
theorem RootLimit.active_only (hL : 0 < L) (htM : t ≤ M) :
    cumulant P s L t m θ (observed L M B) = cumulant P s L t m θ (observed L t B) := by
  have ha := observed_mono (B := B) hL htM
  have he : cumulant P s L t m θ (observed L M B \ observed L t B) = 0 := by
    refine sum_eq_zero fun p _ ↦ ?_
    obtain ⟨hp,hq⟩ := mem_sdiff.mp p.2
    obtain ⟨hp',_,hu⟩ := mem_observed.mp hp
    have hh : ¬cutAt (exp L) t < (p.val:ℝ) :=
      fun hw ↦ hq (mem_observed.mpr ⟨hp',hw,hu⟩)
    have hi : change P s p.val (primeBias L t m θ p.val) = exactMass P s p.val :=
      funext fun u ↦ by simp [change,primeBias,hh]
    rw [primeK,normalization,hi,(H.exact_law hp' s).tsum_eq,log_one]
  rw [cumulant_split ha,he,add_zero]

theorem potential_hits (m : ι → Bool) (θ : ι → ℝ) (a : observed L t B → ι → ℕ) :
    potential L t m θ a = ∑ i, hits i (m i) a * θ i := by
  rw [potential_sum]
  simp only [dotProduct,toRealVec,score,Int.cast_natCast,hits,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ by
    simp [ite_eq_left (mem_observed.mp p.2).2.1]

theorem single_exponents (v : ι → ℝ) :
    exp (∑ i, v i) ≤ 1 + ∑ i, exp (((Fintype.card ι:ℝ)+1) * v i) := by
  have hn : 0 ≤ ∑ i, exp (((Fintype.card ι:ℝ)+1) * v i) :=
    sum_nonneg fun _ _ ↦ (exp_pos _).le
  by_cases hh : ∑ i, v i ≤ 0
  · exact (exp_le_one_iff.mpr hh).trans (le_add_of_nonneg_right hn)
  have he : ∃ i, ∑ j, v j ≤ ((Fintype.card ι:ℝ)+1) * v i := by
    by_contra! h
    have hu := sum_le_sum (s := univ) (fun i _ ↦ (h i).le)
    rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at hu
    linarith
  obtain ⟨i,hi⟩ := he
  exact (exp_le_exp.mpr hi).trans ((single_le_sum
    (f := fun j ↦ exp (((Fintype.card ι:ℝ)+1) * v j))
    (fun _ _ ↦ (exp_pos _).le) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

def noise (ι : Type*) [Fintype ι] (C F : ℝ) := Fintype.card ι + 1 + 32*C + F

def quadratic (P : ι → ℤ[X]) (F U : ℝ) :=
  (((Fintype.card ι:ℝ)+1) * U)^2 * (slopeCeiling P + F)

include H hf in
theorem RootLimit.one_centered (hL : 0 < L) (ht : 1 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t)
    {a : ℝ} (ha : |a| ≤ 1/4) (ha' : |a| ≤ U*y) (s : ι → ℤ)
    (i : ι) (m : Bool) :
    Moment (distribution P s (observed L t B))
      (fun z ↦ exp (a * (hits i m z - t * multiplicity P i)))
      (exp (32*C+F + U^2*(slopeCeiling P+F)*t*y^2)) := by
  have hp : ∀ p ∈ observed L t B, p.Prime := fun p h ↦ (mem_observed.mp h).1
  have hu := hf.approx (one_lt_exp_iff.mpr hL) ht hz
  have hw := Weight.of_sum (distribution_nonneg hp P s) (H.model_law hp s)
  let r := intensity P (observed L t B) i
  have hr : r ≤ (slopeCeiling P + F)*t := by rw [show r = _ from intensity_eq P L B t i]; exact hu.upper i
  have he : |r - t*multiplicity P i| ≤ F := by
    rw [show r = _ from intensity_eq P L B t i,mul_comm]
    exact hu.close i
  have h₁ := H.hit_centered hp s i m ha
  have h₂ : a^2 ≤ (U*y)^2 := by rw [←sq_abs a]; gcongr
  have h₃ : a*(r - t*multiplicity P i) ≤ F :=
    (le_abs_self _).trans (by rw [abs_mul]; exact
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith : |a| ≤ 1)).trans he)
  refine ((h₁.scale (exp_pos (a*(r - t*multiplicity P i))).le).mono hw
    (fun _ ↦ (exp_pos _).le) ?_).weaken ?_
  · intro z
    rw [←exp_add,exp_le_exp]
    unfold r
    linarith
  rw [←exp_add,exp_le_exp]
  change a * (r - t * multiplicity P i) + (a^2*r + 32*C*|a|) ≤ _
  have hn : 0 ≤ r := by unfold r intensity; exact sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  linarith only [h₃,mul_le_mul h₂ hr hn (sq_nonneg _),
    mul_le_mul_of_nonneg_left (by linarith : |a| ≤ 1) H.pos]

theorem constant_absorb {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    1+n*exp z ≤ exp (n+1+z) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_one_le_exp ((n:ℝ)+1)) (exp_pos z).le)
  linarith [one_le_exp_iff.mpr hz]

include H hf in
theorem RootLimit.exponent_bound (hL : 0 < L) (ht : 1 ≤ t) (hz : 3/2 ≤ cutAt (exp L) t)
    (htheta : ∀ i, |θ i| ≤ U*y) (hw : ((Fintype.card ι:ℝ)+1)*U*y ≤ 1/4) (s : ι → ℤ)
    (m : ι → Bool) :
    Moment (distribution P s (observed L t B))
      (fun z ↦ exp (potential L t m θ z - t * (multiplicity P ⬝ᵥ θ)))
      (exp (noise ι C F + quadratic P F U * t * y^2)) := by
  let V (z : observed L t B → ι → ℕ) (i : ι) := (hits i (m i) z - t * multiplicity P i) * θ i
  let n := (Fintype.card ι:ℝ)
  let d := 32*C+F + quadratic P F U * t * y^2
  have hp : ∀ p ∈ observed L t B, p.Prime := fun p h ↦ (mem_observed.mp h).1
  have hu := H.model_law hp s
  have hg : ∀ i, Moment (distribution P s (observed L t B))
      (fun z ↦ exp ((n+1) * V z i)) (exp d) := by
    intro i
    have hh : |(n+1)*θ i| ≤ (n+1)*U*y := by
      have hn : 0 ≤ n+1 := by unfold n; positivity
      rw [abs_mul,abs_of_nonneg hn,mul_assoc]
      exact mul_le_mul_of_nonneg_left (htheta i) hn
    have he := H.one_centered hf hL ht hz (hh.trans hw) hh s i (m i)
    simp only [V,mul_comm _ (θ i),←mul_assoc]
    simpa only [d,quadratic,n,mul_comm _ (θ i),←mul_assoc] using he
  have he := Moment.finite_sum (T := univ) (Z := fun i z ↦ exp ((n+1) * V z i))
    (D := fun _ ↦ exp d) hu (fun i _ ↦ hg i)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  refine (((Moment.const hu 1).add he).mono
    (Weight.of_sum (distribution_nonneg hp P s) hu) (fun _ ↦ (exp_pos _).le) ?_).weaken ?_
  · intro z
    rw [show potential L t m θ z - t * (multiplicity P ⬝ᵥ θ) = ∑ i, V z i from by
      simp only [potential_hits,dotProduct,V,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]]
    exact single_exponents (V z)
  have hd : 0 ≤ d := by
    have := hf.pos
    have := H.pos
    have := zero_le_one.trans (one_le_ceiling P)
    have := zero_le_one.trans ht
    unfold d quadratic
    positivity
  exact (constant_absorb hd (Fintype.card ι)).trans (by
    unfold noise d
    exact exp_le_exp.mpr (le_of_eq (by ring)))

include H hf hI in
theorem RootLimit.cumulant_bound (hL : 0 < L) (ht : 1 ≤ t) (ht' : t ≤ M)
    (hz : 3/2 ≤ cutAt (exp L) t)
    (htheta : ∀ i, |θ i| ≤ U*y) (hw : ((Fintype.card ι:ℝ)+1)*U*y ≤ 1/4) (s : ι → ℤ) :
    cumulant P s L t m θ (observed L M B) - t * (multiplicity P ⬝ᵥ θ) ≤
      noise ι C F + quadratic P F U * t * y^2 := by
  have h := H.exponent_bound hf hL ht hz htheta hw s m
  rw [H.active_only hL ht',←exp_le_exp]
  let T := observed L t B
  have hu := hI.admitted (T := T) (fun p h ↦ (mem_observed.mp h).1)
  have he := (hu.mass H s).mul_right
    (exp (cumulant P s L t m θ T - t * (multiplicity P ⬝ᵥ θ)))
  rw [one_mul] at he
  refine le_trans (le_of_eq (Eq.symm (HasSum.tsum_eq ?_))) h.2
  refine he.congr_fun fun z ↦ ?_
  rw [hu.density H s,mul_assoc,←exp_add,sub_add_sub_cancel]

end Valuations

end
end
end PolynomialVisits
