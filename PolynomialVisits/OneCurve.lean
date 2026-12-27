module

public import PolynomialVisits.RecordRecursion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact record moments for one moving target -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {a t : ℝ} {q : ℕ}

def monomialTest (r : ℕ) (_ : Unit) (u : ℝ) := u^r
def constantShape (a : ℝ) (_ : Unit) := a
def same (_ _ : Unit) : ℝ := 1
def wholeTime (_ : Unit) (_ : ℝ) : ℝ := 1

def rising (a : ℝ) (q : ℕ) := shapeMoment a q / q.factorial

theorem monomial_terminal (r : ℕ) : Terminal (monomialTest r) 1 :=
  ⟨zero_le_one,fun _ ↦ measurable_id.pow_const _, fun _ u hu ↦ by
    rw [monomialTest,Real.norm_of_nonneg (pow_nonneg hu.1.le _)]
    exact pow_le_one₀ hu.1.le hu.2.le⟩

theorem advance_monomial (r : ℕ) :
    advance same wholeTime (monomialTest r) = monomialTest (r+1) := by
  ext
  simp [advance,follow,same,wholeTime,monomialTest,pow_succ']

theorem opening_monomial (a : ℝ) (r : ℕ) (u : ℝ) :
    opening (constantShape a) wholeTime (monomialTest r) u = a * u^r := by
  simp [opening,bonus,constantShape,wholeTime,monomialTest]

theorem rising_zero (ha : 0 < a) : rising a 0 = 1 := by
  simp [rising,shapeMoment,(Gamma_pos_of_pos ha).ne']

theorem rising_step (ha : 0 < a) (q : ℕ) :
    ((q:ℝ)+1) * rising a (q+1) = (a+q) * rising a q := by
  rw [rising,rising,shape_step ha,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem int_power (ht : 0 ≤ t) (q : ℕ) :
    (∫ u in Set.Ioo 0 t, u^q) = t^(q+1) / ((q:ℝ)+1) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,integral_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero]

theorem single_ending (ha : 0 < a) (ha' : a ≤ 1) (q : ℕ) :
    ∀ r : ℕ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ending (constantShape a) same wholeTime (monomialTest r) q t =
        ((q:ℝ) * rising a q) * t^(q+r) / ((q:ℝ)+r) := by
  induction q with
  | zero => intro r t _; simp [ending]
  | succ q ih =>
    have hw (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
        coeffAt (constantShape a) same wholeTime q u = rising a q * u^q := by
      cases q with
      | zero => simp [rising_zero ha]
      | succ q =>
        have he := ih 0 u hu
        rw [show monomialTest 0 = (fun _ _ ↦ 1) by ext; simp [monomialTest],ending_one] at he
        rw [he,Nat.add_zero,Nat.cast_zero,add_zero]
        field_simp
    intro r t ht
    have hc : ∀ b, 0 ≤ constantShape a b ∧ constantShape a b ≤ 1 := fun _ ↦ ⟨ha.le,ha'⟩
    have hd : ∀ b c, 0 ≤ same b c ∧ same b c ≤ 1 := fun _ _ ↦ ⟨zero_le_one,le_rfl⟩
    have hh : Probe wholeTime 1 := probe_one Unit
    have he : (∫ u in Set.Ioo 0 t, coeffAt (constantShape a) same wholeTime q u *
        opening (constantShape a) wholeTime (monomialTest r) u) =
        (rising a q * a) * (t^(q+r+1) / (↑(q+r:ℕ)+1)) := by
      rw [← int_power ht.1,← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [hw u ⟨hu.1.le,hu.2.le.trans ht.2⟩,opening_monomial,pow_add]
      ring
    rw [ending_step hc hd hh (monomial_terminal r) q ht.2,he,advance_monomial,ih _ _ ht]
    push_cast
    rw [rising_step ha]
    ring

theorem single_coeff (ha : 0 < a) (ha' : a ≤ 1) (q : ℕ) :
    recordCoeff (constantShape a) same wholeTime q = rising a q := by
  cases q with
  | zero => rw [record_zero,rising_zero ha]
  | succ q =>
    have he := single_ending ha ha' (q+1) 0 1 ⟨zero_le_one,le_rfl⟩
    rw [show monomialTest 0 = (fun _ _ ↦ 1) by ext; simp [monomialTest],
      ending_one,coeff_one,Nat.cast_zero,add_zero,one_pow,mul_one] at he
    rw [he,add_zero]
    field_simp

theorem single_moment (ha : 0 < a) (ha' : a ≤ 1) (q : ℕ) :
    recordMoment (constantShape a) same wholeTime q = power (gammaLaw a ha) q := by
  rw [recordMoment,single_coeff ha ha',rising]
  change _ = power (ProbabilityTheory.gammaMeasure a 1) q
  rw [gamma_moment ha]
  field_simp

theorem curve_gamma {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ}
    (hv : V.PosDef) (A : Finset ℝ) (p : ℝ → κ → ℝ) (q : ℕ) :
    recordMoment (shapes V (fun _ : Unit ↦ p)) (overlap A (fun _ : Unit ↦ p)) wholeTime q =
    power (gammaLaw (rho V (p (1/2))) (rho_pos ..)) q := by
  have he : overlap A (fun _ : Unit ↦ p) = same := by ext; simp [same,overlap]
  rw [he]
  exact single_moment (rho_pos ..) (rho_le hv _) q

end Occupation

end
end
end PolynomialVisits
