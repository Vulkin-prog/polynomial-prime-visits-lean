module

public import PolynomialVisits.LinearBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The product law, its log moment generating function and its projections -/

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

structure Admitted (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (T : Finset ℕ) (R ρ : ℝ) : Prop where
  size : tiltRadius θ ≤ R
  prime : ∀ p ∈ T, p.Prime
  room : ρ < 1
  bound : ∀ p ∈ T, exp (logRatio L t m θ p) / p ≤ ρ

theorem Admitted.restrict (h : Admitted L t m θ W R ρ) (hT : T ⊆ W) :
    Admitted L t m θ T R ρ :=
  ⟨h.size,fun p hp ↦ h.prime p (hT hp),h.room,fun p hp ↦ h.bound p (hT hp)⟩

def primeK (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (p : ℕ) :=
  log (normalization P s p (primeBias L t m θ p))

def cumulant (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (T : Finset ℕ) := ∑ p : T, primeK P s L t m θ p

def potential (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (a : T → ι → ℕ) :=
  toRealVec (cutSum L t (score m) a) ⬝ᵥ θ

def biasedLaw (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ)
    (T : Finset ℕ) (a : T → ι → ℕ) :=
  ∏ p : T, reweight P s p.val (primeBias L t m θ p) (a p)

theorem biased_split (hT : T ⊆ W) (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) (a : W → ι → ℕ) :
    biasedLaw P s L t m θ W a =
      biasedLaw P s L t m θ T (project hT a) *
      biasedLaw P s L t m θ (W \ T) (project sdiff_subset a) :=
  split_prod hT (fun p ↦ reweight P s p.val (primeBias L t m θ p) (a p))

theorem cumulant_split (hT : T ⊆ W) (P : ι → ℤ[X]) (s : ι → ℤ) (L t : ℝ)
    (m : ι → Bool) (θ : ι → ℝ) :
    cumulant P s L t m θ W = cumulant P s L t m θ T + cumulant P s L t m θ (W \ T) :=
  split_sum hT (fun p ↦ primeK P s L t m θ p)

theorem potential_sum (L t : ℝ) (m : ι → Bool) (θ : ι → ℝ) (a : T → ι → ℕ) :
    potential L t m θ a = ∑ p : T, if cutAt (exp L) t < (p.val:ℝ) then
      toRealVec (score m p (a p)) ⬝ᵥ θ else 0 := by
  simp only [potential,toRealVec,cutSum,dotProduct,Finset.sum_apply,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ by split <;> simp_all only [Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero]

theorem potential_proj {κ : Type*} [Fintype κ] [DecidableEq ι]
    (φ : (ι → ℤ) →+ (κ → ℤ)) (L t : ℝ) (m : ι → Bool) (v : κ → ℝ) (a : T → ι → ℕ) :
    potential L t m (angle φ v) a = toRealVec (level φ L t m a) ⬝ᵥ v := by
  rw [level,←realImage_int,angle_dot]
  rfl

variable (h : Admitted L t m θ T R ρ) (H : RootLimit P C)

include h H in
theorem Admitted.mass (s : ι → ℤ) : HasSum (biasedLaw P s L t m θ T) 1 := by
  have he := pi_mass (ι := T)
    (fun p ↦ (primeBias_bounds m h.size L t p).reweight_nonneg H
      (h.prime _ p.2) s (h.bound _ p.2) h.room)
    (fun p ↦ (primeBias_bounds m h.size L t p).reweight_law H
      (h.prime _ p.2) s (h.bound _ p.2) h.room)
  simpa only [prod_const_one] using! he

include h H in
theorem Admitted.weight (s : ι → ℤ) : Weight (biasedLaw P s L t m θ T) :=
  Weight.of_sum (fun _ ↦ prod_nonneg (fun p _ ↦
    (primeBias_bounds m h.size L t p).reweight_nonneg H
      (h.prime _ p.2) s (h.bound _ p.2) h.room _)) (h.mass H s)

include h H in
theorem Admitted.density (s : ι → ℤ) (a : T → ι → ℕ) :
    biasedLaw P s L t m θ T a =
      distribution P s T a * exp (potential L t m θ a - cumulant P s L t m θ T) := by
  rw [potential_sum,cumulant,←sum_sub_distrib,exp_sum,distribution,←prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  have hz := (primeBias_bounds m h.size L t p).norm_pos H
    (h.prime _ p.2) s (h.bound _ p.2) h.room
  rw [exp_sub,primeK,exp_log hz,reweight,change,primeBias]
  split <;> simp [div_eq_mul_inv,mul_assoc]

include h H in
theorem Admitted.mgf (s : ι → ℤ) :
    HasSum (fun a ↦ distribution P s T a * exp (potential L t m θ a))
      (exp (cumulant P s L t m θ T)) := by
  have he := (h.mass H s).mul_right (exp (cumulant P s L t m θ T))
  rw [one_mul] at he
  refine he.congr_fun fun a ↦ ?_
  rw [h.density H,mul_assoc,←exp_add,sub_add_cancel]

theorem Admitted.project_list (U : Admitted L t m θ W R ρ) (H : RootLimit P C)
    (h : T ⊆ W) (s : ι → ℤ) (a : T → ι → ℕ) :
    total (biasedLaw P s L t m θ W) (project h) a = biasedLaw P s L t m θ T a := by
  let e := splitList (α := ι → ℕ) h
  let f := Matching.block (biasedLaw P s L t m θ W) (project h) a
  have hf := ((U.weight H s).cut (project h) a).sum
  have he (z) : biasedLaw P s L t m θ W (e.symm z) =
      biasedLaw P s L t m θ T z.1 * biasedLaw P s L t m θ (W \ T) z.2 := by
    rw [biased_split h]
    change biasedLaw P s L t m θ T (e (e.symm z)).1 * biasedLaw P s L t m θ (W \ T) (e (e.symm z)).2 = _
    rw [e.apply_symm_apply]
  have hg (z) : f (e.symm z) =
      (if z.1 = a then biasedLaw P s L t m θ T a * biasedLaw P s L t m θ (W \ T) z.2 else 0) := by
    have hh : project h (e.symm z) = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
    simp only [f,Matching.block,hh,he]
    split
    · rename_i h; rw [h]
    rfl
  have hsum : Summable (fun z ↦ f (e.symm z)) := e.symm.summable_iff.mpr hf
  rw [total,←e.symm.tsum_eq f,hsum.tsum_prod,tsum_eq_single a]
  have ht := (U.restrict (show W \ T ⊆ W from sdiff_subset)).mass H s
  · simp [hg,tsum_mul_left,ht.tsum_eq]
  intro b hb
  simp [hg,hb]

end Valuations

end
end
end PolynomialVisits
