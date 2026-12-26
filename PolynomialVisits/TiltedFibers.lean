module

public import PolynomialVisits.PackedFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential moments restricted to any projected cell -/

namespace PolynomialVisits
open MeasureTheory Finset Filter Real
open scoped NNReal Topology Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {t : ι → ℝ≥0} {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
  {j H B : ℝ} {k w : κ → ℤ} {n : ℕ}

def tiltMass (s : ℝ≥0) (v : ℝ) : ℝ≥0 := ⟨s * exp v,by positivity⟩

theorem atom_tilt_eq (s : ℝ≥0) (v : ℝ) (x : ℤ) :
    atom s x * exp (v * ((x:ℝ)-s)) = exp (s * (exp v - 1 - v)) * atom (tiltMass s v) x := by
  by_cases hx : 0 ≤ x
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:ℤ) = x := ⟨x.toNat,Int.toNat_of_nonneg hx⟩
    rw [atom_nat,atom_nat,Int.cast_natCast,mass,mass]
    change _ = _ * (exp (-(s * exp v)) * (s * exp v)^n / (n.factorial:ℝ))
    rw [mul_pow,← exp_natCast_mul]
    have he : exp (-(s:ℝ)) * exp (v * ((n:ℝ) - s)) =
        exp (s * (exp v - 1 - v)) * exp (-(s * exp v)) * exp (n * v) := by
      simp only [← exp_add]
      congr 1
      ring
    calc
      _ = exp (-(s:ℝ)) * exp (v * ((n:ℝ) - s)) * ((s:ℝ)^n / n.factorial) := by ring
      _ = _ := by rw [he]; ring
  simp [atom,hx]

def exponentAt (t : ι → ℝ≥0) (v : ι → ℝ) (x : ι → ℤ) :=
  ∑ i, v i * ((x i:ℝ) - t i)

def changed (t : ι → ℝ≥0) (v : ι → ℝ) (i : ι) := tiltMass (t i) (v i)

theorem tilt_eq (t : ι → ℝ≥0) (v : ι → ℝ) (x : ι → ℤ) :
    qMass t x * exp (exponentAt t v x) =
    exp (∑ i, t i * (exp (v i) - 1 - v i)) * qMass (changed t v) x := by
  rw [exponentAt,qMass_prod,qMass_prod,exp_sum,exp_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ atom_tilt_eq _ _ _

theorem tilt_uniform (hj : 1 ≤ j) (ht : ∀ i, (t i:ℝ) ≤ B*j)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1 / √j) :
    (∑ i, t i * (exp (v i) - 1 - v i)) ≤ Fintype.card ι * B := by
  have hj' : 0 < j := by linarith
  have hu : 1 ≤ √j := by simpa using sqrt_le_sqrt hj
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) : t i * (exp (v i) - 1 - v i) ≤ B := by
    have hh := (hv i).trans (one_div_le_one_div_of_le zero_lt_one hu)
    rw [div_one] at hh
    have hq := pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    rw [sq_abs,div_pow,sq_sqrt hj'.le,one_pow] at hq
    have hh' := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hh)
    refine (mul_le_mul_of_nonneg_left (hh'.trans hq) (t i).coe_nonneg).trans ?_
    rw [mul_one_div, div_le_iff₀ hj']
    exact ht i
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum h

def tiltedMax (d n : ℕ) (H B : ℝ) := exp (d * B) * maxPrice d n (H * exp (-1))

theorem Lifts.tilted_max (hl : Lifts φ l) (hh : 0 < H) (hj : 1 ≤ j)
    (ht : ∀ i, H*j ≤ (t i:ℝ)) (hu : ∀ i, (t i:ℝ) ≤ B*j)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1 / √j) (k : κ → ℤ) :
    Summable (fun x ↦ qMass t x * exp (exponentAt t v x)) ∧
    √j ^ Fintype.card κ * pushMass φ (fun x ↦ qMass t x * exp (exponentAt t v x)) k ≤
      tiltedMax (Fintype.card ι) (liftSize l) H B := by
  have hz : 1 ≤ √j := by simpa using sqrt_le_sqrt hj
  have hk (i : ι) : H * exp (-1) * j ≤ (changed t v i:ℝ) := by
    have hx := (hv i).trans (one_div_le_one_div_of_le zero_lt_one hz)
    rw [div_one] at hx
    rw [mul_right_comm]
    exact mul_le_mul (ht i) (exp_le_exp.mpr (abs_le.mp hx).1) (exp_pos _).le (t i).coe_nonneg
  have he := hl.pcmax (by positivity) hj hk k
  have ha := exp_le_exp.mpr (tilt_uniform hj hu hv)
  have hc := (qMass_sum (changed t v)).summable
  simp_rw [tilt_eq]
  refine ⟨hc.mul_left _, ?_⟩
  rw [pushMass,tsum_mul_left,mul_left_comm]
  exact mul_le_mul ha he (mul_nonneg (by positivity)
    (pushMass_nonneg _ (qMass_nonneg _) _)) (exp_pos _).le

end
end
end PolynomialVisits
