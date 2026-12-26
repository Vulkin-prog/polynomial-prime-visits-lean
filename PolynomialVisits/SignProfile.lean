module

public import PolynomialVisits.BothSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every bounded test of the small sign, including all real frequencies -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable (h : Carries E Z W f σ S)

theorem density_test (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (F : ℕ → ℂ) (j : ℕ) (u : ℕ → ℂ) :
    HasSum (fun k ↦ density E Z F j k * u k) (complexMean E (fun x ↦ F x * u (Z j x))) := by
  have hh (x : ℕ) : HasSum (fun k ↦ (if Z j x = k then F x else 0) * u k) (F x * u (Z j x)) := by
    refine (hasSum_ite_eq' (Z j x) (F x * u (Z j x))).congr_fun fun k ↦ ?_
    split <;> simp_all
  refine ((hasSum_sum (s := E) fun x _ ↦ hh x).div_const (E.card:ℂ)).congr_fun fun k ↦ ?_
  rw [density,complexMean,←sum_mul,div_mul_eq_mul_div]

include h in
theorem Carries.max_tv (hj : j ∈ S) (b : ℝ) :
    variationNorm (discrepancy E Z b f j) ≤ totalError E Z W f σ b j := by
  have hh (k : ℕ) : ‖discrepancy E Z b f j k‖ ≤
      ‖tvError E Z W f σ b j true k‖ + ‖tvError E Z W f σ b j false k‖ := by
    have he : tvError E Z W f σ b j true k - tvError E Z W f σ b j false k =
        -parity k * discrepancy E Z b f j k := by
      rw [h.tv hj,h.tv hj]
      simp only [splitWeight,sign,Bool.false_eq_true,↓reduceIte]
      ring
    have he' := norm_sub_le (tvError E Z W f σ b j true k) (tvError E Z W f σ b j false k)
    rw [he,norm_mul,norm_neg,parity_norm,one_mul] at he'
    exact he'
  have hu := (h.cell_sum hj b true).1.norm
  have hv := (h.cell_sum hj b false).1.norm
  rw [totalError,Fintype.sum_bool,variationNorm,variationNorm,variationNorm,←hu.tsum_add hv]
  exact (discrepancy_sum ..).norm.tsum_le_tsum hh (hu.add hv)

def signedMean (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (j : ℕ) (u : ℕ → ℂ) :=
  complexMean E (fun x ↦ W x * sign (σ j x) * u (Z j x))

include h in
theorem Carries.profile_sum (hj : j ∈ S) (b : ℝ) (u : ℕ → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    HasSum (fun k ↦ discrepancy E Z b f j k * (parity k * u k))
      (signedMean E Z W σ j u -
        complexMean E f * ∑' k, (mass (b*j) k:ℂ) * (parity k * u k)) := by
  have he : signedMean E Z W σ j u =
      complexMean E (fun x ↦ f x * (parity (Z j x) * u (Z j x))) := by
    unfold signedMean complexMean
    refine congrArg (· / (E.card:ℂ)) (sum_congr rfl fun x hx ↦ ?_)
    dsimp only
    rw [h j hj x hx,mul_assoc (W x * sign (σ j x)),←mul_assoc (parity _),parity_sq,one_mul]
  have hm : Summable (fun k ↦ (mass (b*j) k:ℂ) * (parity k * u k)) := by
    refine Summable.of_norm_bounded (mass_sum (b*j)).norm fun k ↦ ?_
    rw [norm_mul,Complex.norm_real,norm_mul,parity_norm,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu k)
  rw [he]
  refine ((density_test E Z f j (fun k ↦ parity k * u k)).sub
    (hm.hasSum.mul_left (complexMean E f))).congr_fun fun k ↦ ?_
  rw [discrepancy,sub_mul,mul_assoc]

include h in
theorem Carries.profile (hj : j ∈ S) (b : ℝ) (u : ℕ → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ‖signedMean E Z W σ j u -
        complexMean E f * ∑' k, (mass (b*j) k:ℂ) * (parity k * u k)‖ ≤
      totalError E Z W f σ b j := by
  have hs := h.profile_sum hj b u hu
  rw [←hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    ((hs.summable.norm.tsum_le_tsum (fun k ↦ ?_) (discrepancy_sum ..).norm).trans (h.max_tv hj b))
  rw [norm_mul,norm_mul,parity_norm,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu k)

def phase (θ : ℝ) (k : ℕ) := wave (k*θ)

theorem signed_poisson (t θ : ℝ) :
    (∑' k, (mass t k:ℂ) * (parity k * phase θ k)) =
      Complex.exp (-(t:ℂ) * (1 + wave θ)) := by
  let z := -(t:ℂ)*wave θ
  have he (k : ℕ) : phase θ k = wave θ ^ k := by
    unfold phase wave
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_natCast_mul]
  have hs : (∑' k : ℕ, z^k / (k.factorial:ℂ)) = Complex.exp z :=
    (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.trans (congrFun Complex.exp_eq_exp_ℂ z).symm
  rw [show -(t:ℂ)*(1+wave θ) = ((-t:ℝ):ℂ) + z by unfold z; push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,← hs,← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [he,show z = (t:ℂ)*(-1)*wave θ by unfold z; ring,mul_pow,mul_pow]
  unfold mass parity
  push_cast
  ring

include h in
theorem Carries.frequency (hj : j ∈ S) (b θ : ℝ) :
    ‖signedMean E Z W σ j (phase θ) - complexMean E f *
      Complex.exp (-((b*j:ℝ):ℂ) * (1 + wave θ))‖ ≤ totalError E Z W f σ b j := by
  rw [←signed_poisson]
  exact h.profile hj b (phase θ) (fun _ ↦ (wave_norm _).le)

end
end
end PolynomialVisits.Signs
