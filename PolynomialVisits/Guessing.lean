module

public import PolynomialVisits.NearParity
public import PolynomialVisits.AveragedSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The best sign prediction from the observed count -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Signs
open Filter Polynomial Valuations
open scoped Topology NNReal

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

def success (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (σ : ℕ → ℕ → Bool)
    (j : ℕ) (g : ℕ → Bool) :=
  (∑ z ∈ E, if σ j z = g (Z j z) then (1:ℝ) else 0) / E.card

def best (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (σ : ℕ → ℕ → Bool) (j : ℕ) :=
  ⨆ g : ℕ → Bool, success E Z σ j g

theorem signs_match (a c : Bool) :
    (2:ℂ) * (if a = c then 1 else 0) = 1 + sign a * sign c := by
  cases a <;> cases c <;> norm_num [sign]

theorem success_eq (hE : 0 < E.card) (Z : ℕ → ℕ → ℕ) (σ : ℕ → ℕ → Bool)
    (j : ℕ) (g : ℕ → Bool) :
    2 * success E Z σ j g =
      1 + (signedMean E Z (fun _ ↦ 1) σ j (sign ∘ g)).re := by
  have he : (2:ℂ) * (success E Z σ j g:ℂ) =
      complexMean E (fun _ ↦ 1) + signedMean E Z (fun _ ↦ 1) σ j (sign ∘ g) := by
    unfold success signedMean complexMean
    push_cast
    rw [←mul_div_assoc,mul_sum,←add_div,←sum_add_distrib]
    congr 1
    exact sum_congr rfl fun z _ ↦ by
      have hh := signs_match (σ j z) (g (Z j z))
      by_cases hg : σ j z = g (Z j z) <;> simpa [hg] using hh
  rw [complex_one hE] at he
  simpa [Complex.mul_re] using congrArg Complex.re he

theorem poisson_total (t : ℝ) : ∑' k, mass t k = 1 := by
  have hh (k : ℕ) : phase π k = parity k := by
    rw [parity,←wave_pi,phase,wave,wave,Complex.ofReal_mul,Complex.ofReal_natCast,
      mul_left_comm,Complex.exp_natCast_mul]
  have he := signed_poisson t π
  simp only [wave_pi,add_neg_cancel,mul_zero,Complex.exp_zero,hh,parity_sq,mul_one] at he
  exact Complex.ofReal_injective (by rw [Complex.ofReal_tsum,he,Complex.ofReal_one])

theorem profile_modulus (ht : 0 < t) (u : ℕ → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ‖∑' k, (mass t k:ℂ) * (parity k * u k)‖ ≤ 1 := by
  have he (k : ℕ) : ‖(mass t k:ℂ) * (parity k * u k)‖ ≤ mass t k := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos ht k),
      parity_norm,one_mul]
    exact mul_le_of_le_one_right (mass_pos ht k).le (hu k)
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    he (mass_sum t))).trans ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    he (mass_sum t)).tsum_le_tsum he (mass_sum t) |>.trans_eq (poisson_total t))

theorem Carries.upper (h : Carries E Z (fun _ ↦ 1) f σ S)
    (hE : 0 < E.card) (hb : 0 < b) (hj : j ∈ S) (hj' : 0 < j) (g : ℕ → Bool) :
    2*success E Z σ j g ≤ 1 + ‖complexMean E f‖ + totalError E Z (fun _ ↦ 1) f σ b j := by
  have hg (k : ℕ) : ‖(sign ∘ g) k‖ ≤ 1 := (sign_norm _).le
  have hh := h.profile hj b _ hg
  have ht := (norm_sub_norm_le ..).trans hh
  rw [norm_mul] at ht
  have hu := mul_le_of_le_one_right (norm_nonneg (complexMean E f))
    (profile_modulus (show 0 < b*j by positivity) _ hg)
  rw [success_eq hE]
  linarith [Complex.abs_re_le_norm (signedMean E Z (fun _ ↦ 1) σ j (sign ∘ g)),
    le_abs_self (signedMean E Z (fun _ ↦ 1) σ j (sign ∘ g)).re]

def guess (flip : Bool) : ℕ → Bool
  | 0 => flip
  | k+1 => !(guess flip k)

theorem guess_eq (flip : Bool) (k : ℕ) :
    sign (guess flip k) = sign flip * parity k := by
  induction k with
  | zero => simp [guess,parity]
  | succ k ih =>
    have hn (a : Bool) : sign (!a) = -sign a := by cases a <;> simp [sign]
    rw [guess,hn,ih,parity,parity,pow_succ]
    ring

theorem Carries.simple (h : Carries E Z (fun _ ↦ 1) f σ S) (hj : j ∈ S)
    (flip : Bool) : signedMean E Z (fun _ ↦ 1) σ j (sign ∘ guess flip) =
      sign flip * complexMean E f := by
  unfold signedMean complexMean
  rw [←mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun z hz ↦ ?_
  simp only [Function.comp_apply,guess_eq,h j hj z hz]
  ring

theorem Carries.optimal (h : Carries E Z (fun _ ↦ 1) f σ S)
    (hE : 0 < E.card) (hb : 0 < b) (hj : j ∈ S) (hj' : 0 < j) :
    (1+|(complexMean E f).re|)/2 ≤ best E Z σ j ∧
    best E Z σ j ≤ (1+‖complexMean E f‖+totalError E Z (fun _ ↦ 1) f σ b j)/2 := by
  have hu (g : ℕ → Bool) : success E Z σ j g ≤
      (1+‖complexMean E f‖+totalError E Z (fun _ ↦ 1) f σ b j)/2 := by
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact h.upper hE hb hj hj' g
  have hm : BddAbove (Set.range (success E Z σ j)) :=
    ⟨_,Set.forall_mem_range.mpr hu⟩
  have hl (a : Bool) : 1 + (sign a * complexMean E f).re ≤ 2 * best E Z σ j := by
    rw [←h.simple hj,←success_eq hE]
    exact mul_le_mul_of_nonneg_left (le_ciSup hm (guess a)) (by norm_num)
  refine ⟨?_,ciSup_le hu⟩
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  rcases le_total 0 (complexMean E f).re with hp|hp
  · rw [abs_of_nonneg hp]
    simpa [sign] using hl false
  rw [abs_of_nonpos hp]
  simpa [sign] using hl true

theorem prediction (hP : Regular P) : ∀ᶠ x : ℝ in atTop,
    ∀ j ∈ indices x,
    let f := full P (fun _ ↦ 1)
    let m := ‖complexMean (dyad x) f‖
    let r := best (dyad x) (largeCount P x) (smallSign P x) j
    let D := totalError (dyad x) (largeCount P x) (fun _ ↦ 1) f
      (smallSign P x) (factorCount P) j
    (1+m)/2 ≤ r ∧ r ≤ (1+m+D)/2 := by
  filter_upwards [eventual_value hP.ne,eventually_ge_atTop (4:ℝ)] with x hn hx
  intro j hj
  have he : 0 < (dyad x).card :=
    Nat.cast_pos.mp ((exp_pos _).trans_le (interval_size hx))
  have hh := (carries hn (fun _ ↦ 1)).optimal he hP.positive hj (mem_Icc.mp hj).1
  refine ⟨?_,hh.2⟩
  let μ : ℝ := (∑ n ∈ dyad x, (ArithmeticFunction.liouville (sizeValue P n):ℝ))/(dyad x).card
  have heq : complexMean (dyad x) (full P (fun _ ↦ 1)) = (μ:ℂ) := by
    simp [complexMean,μ,full]
  have hμ : ‖complexMean (dyad x) (full P (fun _ ↦ 1))‖ =
      |(complexMean (dyad x) (full P (fun _ ↦ 1))).re| := by
    rw [heq,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  simpa only [hμ] using hh.1

end Signs

end
end
end PolynomialVisits
