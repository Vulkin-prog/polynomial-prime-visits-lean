module

public import PolynomialVisits.PositiveExcess
public import PolynomialVisits.AlternatingBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic criteria for the vanishing of the sign bias -/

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

theorem real_mean_bound (hW : ∀ a ∈ dyad x, ‖W a‖ ≤ 1) : |densityMean x W| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (mean_le hW)

theorem averages (hP : Regular P) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ x : ℝ in atTop,
      ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → Icc 1 n ⊆ indices x →
      |excess (levels P x W) (densityMean x W) n - (|densityMean x (full P W)|)| ≤ C/√(lengthH n) ∧
      |squares (levels P x W) n -
        (densityMean x W^2 + densityMean x (full P W)^2)| ≤ D/√(lengthH n) := by
  obtain ⟨C,hC,h⟩ := alternating hP
  refine ⟨2*√C+1,C+4*√C+2,by positivity,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro W hW n hn hs
  have ha := hx W hW n hs
  have hb := real_mean_bound (full_bound P hW)
  exact ⟨ha.excess hb hn, ha.squares (real_mean_bound hW) hb hC hn⟩

theorem excess_iff (hP : Regular P) (V : ℝ → ℕ → ℂ)
    (hV : ∀ᶠ x : ℝ in atTop, ∀ a ∈ dyad x, ‖V x a‖ ≤ 1)
    {J : ℝ → ℕ} (hj : Tendsto J atTop atTop)
    (hs : ∀ᶠ x : ℝ in atTop, Icc 1 (J x) ⊆ indices x) :
    Tendsto (fun x ↦ excess (levels P x (V x)) (densityMean x (V x)) (J x)) atTop (𝓝 0) ↔
      Tendsto (fun x ↦ densityMean x (full P (V x))) atTop (𝓝 0) := by
  obtain ⟨C,_,_,_,hc⟩ := averages hP
  let a := fun x ↦ excess (levels P x (V x)) (densityMean x (V x)) (J x)
  let b := fun x ↦ |densityMean x (full P (V x))|
  have he : Tendsto (fun x ↦ a x - b x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_sqrt_atTop.comp (lengthH_top.comp hj)).const_div_atTop C)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hc,hV,hs,hj.eventually (eventually_ge_atTop 1)] with x hx hv ht hn
    exact (hx (V x) hv (J x) hn ht).1
  rw [tendsto_zero_iff_abs_tendsto_zero (fun x ↦ densityMean x (full P (V x)))]
  change Tendsto a atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 0)
  constructor
  · intro h;simpa only [sub_sub_cancel,sub_zero] using h.sub he
  intro h;simpa only [sub_add_cancel,add_zero] using he.add h

end Signs

end
end
end PolynomialVisits
