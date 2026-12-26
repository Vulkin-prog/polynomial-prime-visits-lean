module

public import PolynomialVisits.SignProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real dyadic endpoints and the default unconditioned cutoff -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

def dyad (x : ℝ) := Ioc ⌊x⌋₊ ⌊2*x⌋₊
def origin (x : ℝ) (a : ℕ) := a + ⌊x⌋₊ + 1
def shiftsAt (x : ℝ) := fun _ : Unit ↦ (⌊x⌋₊:ℤ)+1
def lastTime (x : ℝ) := log (log x) - log (log (3/2))
def indices (x : ℝ) := Icc 1 ⌊log (log x)⌋₊
def singlePoly (P : ℤ[X]) := fun _ : Unit ↦ P
def sizeValue (P : ℤ[X]) (n : ℕ) := (P.eval (n:ℤ)).natAbs

theorem mem_dyad (hx : 0 ≤ x) : n ∈ dyad x ↔ x < n ∧ (n:ℝ) ≤ 2*x := by
  rw [dyad,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by positivity)]

theorem in_interval (h : n ∈ range (dyad x).card) : origin x n ∈ dyad x := by
  rw [dyad,Nat.card_Ioc,mem_range] at h
  rw [origin,dyad,mem_Ioc]
  omega

theorem reindex (x : ℝ) (f : ℕ → ℂ) :
    complexMean (range (dyad x).card) (f ∘ origin x) = complexMean (dyad x) f := by
  rw [complexMean,complexMean,card_range]
  refine congrArg (· / ((dyad x).card:ℂ)) (sum_bij' (fun a _ ↦ origin x a)
    (fun n _ ↦ n - ⌊x⌋₊ - 1) (fun _ h ↦ in_interval h) ?_ ?_ ?_ (fun _ _ ↦ rfl))
  · intro n h
    rw [dyad,mem_Ioc] at h
    rw [dyad,Nat.card_Ioc,mem_range]
    omega
  · intro a _
    unfold origin
    omega
  intro n h
  rw [dyad,mem_Ioc] at h
  unfold origin
  omega

theorem eval_origin (P : ℤ[X]) (x : ℝ) (n : ℕ) (i : Unit) :
    value (singlePoly P) (shiftsAt x) n i = P.eval (origin x n:ℤ) := by
  simp [value,singlePoly,shiftsAt,origin,add_assoc]

theorem ell_le (x : ℝ) : log (log x) ≤ lastTime x := by
  unfold lastTime
  have h := (log_nonpos (log_pos (by norm_num : (1:ℝ) < 3/2)).le
    ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)))
  linarith

theorem last_cut (hx : 1 < x) : cutAt (exp (log x)) (lastTime x) = 3/2 := by
  have hh : 0 < log x := log_pos hx
  have hg : 0 < log (3/2) := log_pos (by norm_num)
  rw [cutAt,Real.rpow_def_of_pos (exp_pos _),log_exp,lastTime,neg_sub,exp_sub,
    exp_log hh,exp_log hg,mul_div_cancel₀ _ hh.ne',exp_log (by norm_num : (0:ℝ) < 3/2)]

theorem last_empty (hx : 1 < x) : frozen (log x) (lastTime x) = ∅ := by
  rw [frozen,last_cut hx]
  ext p
  simp only [Nat.mem_primesLE,notMem_empty,iff_false]
  rintro ⟨hh,hp⟩
  have hu := hp.two_le
  have he : (2:ℝ) ≤ 3/2 := by exact_mod_cast (Nat.le_floor_iff (by norm_num : (0:ℝ) ≤ 3/2)).mp (hu.trans hh)
  norm_num at he

theorem interval_size (hx : 4 ≤ x) : exp (1/2 * log x) ≤ ((dyad x).card:ℝ) := by
  have hp : 0 < x := by linarith
  have he : (exp (1/2 * log x))^2 = x := by
    rw [sq,←exp_add,show 1/2 * log x + 1/2 * log x = log x by ring,exp_log hp]
  have hw : x-1 ≤ ((dyad x).card:ℝ) := by
    have hh : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.floor_mono (by linarith)
    rw [dyad,Nat.card_Ioc,Nat.cast_sub hh]
    linarith [Nat.floor_le hp.le,Nat.lt_floor_add_one (2*x)]
  exact le_trans (by nlinarith [exp_pos (1/2 * log x)]) hw

end
end
end PolynomialVisits.Signs
