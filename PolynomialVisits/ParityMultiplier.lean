module

public import PolynomialVisits.ScalarStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Stein residual and the frequency multiplier for the small sign -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable (h : Carries E Z W f σ S)

def signedCell (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W : ℕ → ℂ) (σ : ℕ → ℕ → Bool)
    (j k : ℕ) := density E Z (fun x ↦ W x * sign (σ j x)) j k

def signedStep (b : ℝ) (j : ℕ) (u : ℕ → ℂ) (k : ℕ) :=
  u k + (((k:ℝ) + 1)/(b*j) : ℝ) * u (k+1)

include h in
theorem Carries.signed_cell (hj : j ∈ S) (k : ℕ) :
    density E Z f j k = parity k * signedCell E Z W σ j k := by
  unfold signedCell density complexMean
  rw [←mul_div_assoc,mul_sum]
  refine congrArg (· / (E.card:ℂ)) (sum_congr rfl fun x hx ↦ ?_)
  dsimp only
  rw [h j hj x hx]
  by_cases hk : Z j x = k
  · simp [hk,mul_comm]
  simp [hk]

include h in
theorem Carries.signed_step (hj : j ∈ S) (b : ℝ) (k : ℕ) :
    ‖signedStep b j (signedCell E Z W σ j) k‖ =
      ‖firstStein (b*j) (density E Z f j) k‖ := by
  have he : firstStein (b*j) (density E Z f j) k =
      -parity k * signedStep b j (signedCell E Z W σ j) k := by
    rw [firstStein,signedStep,h.signed_cell hj,h.signed_cell hj]
    unfold parity
    rw [pow_succ]
    ring
  rw [he,norm_mul,norm_neg,parity_norm,one_mul]

theorem parity_wave (k : ℕ) (θ : ℝ) :
    parity (k+1) * phase θ (k+1) = -(wave θ) * (parity k * phase θ k) := by
  rw [phase,phase,Nat.cast_succ,add_mul,one_mul,wave_add,parity,parity,pow_succ]
  ring

theorem difference_series {g : ℕ → ℂ} {θ : ℝ} {a : ℂ}
    (hs : HasSum (fun k ↦ g k * (parity k * phase θ k)) a) :
    HasSum (fun k ↦ firstDiff g k * (parity k * phase θ k)) (-(1+wave θ)*a) := by
  have he : HasSum (fun k ↦ previous g k * (parity k * phase θ k)) (-wave θ * a) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [sum_range_one,previous,zero_mul,sub_zero]
    refine (hs.mul_left (-wave θ)).congr_fun fun k ↦ ?_
    rw [previous,parity_wave]
    ring
  rw [show -(1+wave θ)*a = -wave θ*a - a by ring]
  refine (he.sub hs).congr_fun fun k ↦ ?_
  rw [firstDiff,sub_mul]

include h in
theorem Carries.strong (hj : j ∈ S) (b θ : ℝ) :
    ‖1 + wave θ‖ * ‖bandError E Z W f σ b j θ‖ ≤
      variationNorm (firstDiff (discrepancy E Z b f j)) := by
  have hs := h.profile_sum hj b (phase θ) (fun _ ↦ (wave_norm _).le)
  rw [signed_poisson] at hs
  have hu := difference_series hs
  rw [←norm_neg (1+wave θ),←norm_mul,bandError,←hu.tsum_eq]
  refine (norm_tsum_le_tsum_norm hu.summable.norm).trans_eq ?_
  refine tsum_congr fun k ↦ ?_
  rw [norm_mul,norm_mul,parity_norm,phase,wave_norm,one_mul,mul_one]

def FrequencyBounds (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (S : Finset ℕ) (Q R : ℝ) :=
  (∀ j ∈ S, Summable (signedStep b j (signedCell E Z W σ j))) ∧
  (∑ j ∈ S, variationNorm (signedStep b j (signedCell E Z W σ j))^2 ≤ R) ∧
  ∑ j ∈ S, (⨆ θ, ‖1 + wave θ‖^2 * ‖bandError E Z W f σ b j θ‖^2) ≤ Q

include h in
theorem Carries.frequency_bounds (hc : DifferenceBounds E Z b S Q R)
    (hf : ∀ a ∈ E, ‖f a‖ ≤ 1) : FrequencyBounds E Z W f σ b S Q R := by
  obtain ⟨hs,hd,ht⟩ := hc f hf
  refine ⟨fun j hj ↦ ?_,le_trans (le_of_eq (sum_congr rfl ?_)) ht,
    le_trans (sum_le_sum ?_) hd⟩
  · apply Summable.of_norm
    exact (hs j hj).2.norm.congr fun k ↦ (h.signed_step hj b k).symm
  · intro j hj
    exact congrArg (fun x : ℝ ↦ x^2) (tsum_congr (h.signed_step hj b))
  intro j hj
  apply ciSup_le
  intro θ
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.strong hj b θ) _

theorem strong_frequency {P : ℤ[X]} (hP : Regular P) : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
    FrequencyBounds (dyad x) (largeCount P x) W (full P W) (smallSign P x)
      (factorCount P) (indices x) Q R := by
  obtain ⟨Q,R,hc⟩ := dyadic_differences hP
  refine ⟨Q,R,?_⟩
  filter_upwards [hc,eventual_value hP.ne] with x hc hn
  exact fun W hW ↦ (carries hn W).frequency_bounds hc (full_bound P hW)

end
end
end PolynomialVisits.Signs
