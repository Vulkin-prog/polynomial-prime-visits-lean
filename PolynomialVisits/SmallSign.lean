module

public import PolynomialVisits.PrimeSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign theorem on the actual dyadic interval for all sufficiently large real endpoints -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}

theorem reindex_density {Y : ℕ → ℕ → ℕ}
    (hy : ∀ j, ∀ n ∈ range (dyad x).card, Y j n = Z j (origin x n))
    (F : ℕ → ℂ) (j k : ℕ) :
    density (range (dyad x).card) Y (F ∘ origin x) j k =
      density (dyad x) Z F j k := by
  rw [density,density,←reindex x (fun y ↦ if Z j y = k then F y else 0),complexMean,complexMean]
  refine congrArg (· / ((range (dyad x).card).card:ℂ)) (sum_congr rfl fun n hn ↦ ?_)
  simp only [Function.comp_apply,hy j n hn]

theorem reindex_controls {Y : ℕ → ℕ → ℕ}
    (hy : ∀ j, ∀ n ∈ range (dyad x).card, Y j n = Z j (origin x n))
    (h : Controls (range (dyad x).card) Y b S Q R) :
    Controls (dyad x) Z b S Q R := by
  intro F hF
  obtain ⟨hu,B,hb,hr⟩ := h (F ∘ origin x) (fun n hn ↦ hF _ (in_interval hn))
  have he (j) : discrepancy (range (dyad x).card) Y b (F ∘ origin x) j =
      discrepancy (dyad x) Z b F j := by
    funext k
    rw [discrepancy,discrepancy,reindex x F,reindex_density hy]
  simp_rw [he] at hu
  refine ⟨hu,B,fun j hj k ↦ ?_,hr⟩
  have hh := hb j hj k
  rw [localError,reindex x F,reindex_density hy] at hh
  exact hh

def Regular (P : ℤ[X]) :=
  0 < P.natDegree ∧ (P.map (Int.castRingHom ℚ)).Separable

theorem Regular.family (h : Regular P) : Family (singlePoly P) :=
  ⟨fun _ ↦ h.1,fun _ ↦ h.2⟩

theorem Regular.ne (h : Regular P) : P ≠ 0 := by
  intro he
  have := h.1
  simp [he] at this

theorem Regular.positive (h : Regular P) : 0 < (factorCount P:ℝ) :=
  zero_lt_one.trans_le (h.family.positive ())

theorem dyadic_controls (hP : Regular P) : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop,
    Controls (dyad x) (largeCount P x) (factorCount P) (indices x) Q R := by
  obtain ⟨B,hB,h⟩ := eventual_setting hP.ne
  obtain ⟨Q,R,T,hc⟩ := controls hP.family (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 1/2) hB
  refine ⟨Q,R,?_⟩
  filter_upwards [h,eventually_time T,tendsto_log_atTop.eventually hc,eventually_gt_atTop 0]
    with x hx ht hu h0
  have hh := hu hx.1 ht.1 ht.2 (show indices x ⊆ Icc 1 ⌊log (log x)⌋₊ from Subset.rfl)
    (fun _ ↦ true)
  rw [hx.2.1] at hh
  exact reindex_controls (fun j _ hn ↦ translated_count h0 hx.2.2.1 j hn) hh

def bandError (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (j : ℕ) (θ : ℝ) :=
  signedMean E Z W σ j (phase θ) - complexMean E f *
    Complex.exp (-((b*j:ℝ):ℂ) * (1 + wave θ))

def Profile (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (W f : ℕ → ℂ)
    (σ : ℕ → ℕ → Bool) (b : ℝ) (S : Finset ℕ) (C : ℝ) :=
  Both E Z W f σ b S C ∧
  ∀ j ∈ S, (∀ ε, Summable (tvError E Z W f σ b j ε)) ∧
    (∀ u : ℕ → ℂ, (∀ k, ‖u k‖ ≤ 1) →
      ‖signedMean E Z W σ j u - complexMean E f * ∑' k, (mass (b*j) k:ℂ) * (parity k * u k)‖ ≤
        totalError E Z W f σ b j) ∧
    (⨆ θ, ‖bandError E Z W f σ b j θ‖) ≤ totalError E Z W f σ b j

/-- Theorem 11.1 for any complex weight bounded by one on the sample.
Taking weight one gives Liouville. Taking `squareWeight` gives Möbius by
`full_square`. The profile includes all tests as well as (frequency). -/
theorem small_sign (hP : Regular P) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ n ∈ dyad x, ‖W n‖ ≤ 1) →
    Profile (dyad x) (largeCount P x) W (full P W) (smallSign P x) (factorCount P)
      (indices x) C := by
  obtain ⟨Q,R,hc⟩ := dyadic_controls hP
  refine ⟨4*Q+R,?_⟩
  filter_upwards [hc,eventual_value hP.ne] with x h hn
  intro W hW
  have hh := carries hn W
  exact ⟨hh.both h hW (full_bound P hW),fun j hj ↦
    ⟨fun ε ↦ (hh.cell_sum hj _ ε).1,hh.profile hj _,ciSup_le (hh.frequency hj _)⟩⟩

end
end
end PolynomialVisits.Signs
