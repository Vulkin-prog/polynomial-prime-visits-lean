module

public import PolynomialVisits.ChowlaLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting two finite sets of high harmonic mass from the iterated upper limit -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : ℤ[X]} {x B L M : ℝ}
variable {J : Set ℕ} {a δ C : ℝ} {r : ℕ}

def harmonicTerm (J : Set ℕ) (r j : ℕ) :=
  if j ∈ J ∧ j % 2 = r then 1/(j:ℝ) else 0

def BothParities (J : Set ℕ) :=
  ∀ r : ℕ, r < 2 → ¬Summable (harmonicTerm J r)

def PositiveBound (J : Set ℕ) :=
  limsup (fun j : ℕ ↦ limsup
    (fun x : ℝ ↦ ((√(j:ℝ) * positiveCount x j : ℝ) : EReal)) atTop)
    (atTop ⊓ 𝓟 J) ≤ (threshold:EReal)

theorem harmonic_univ : BothParities Set.univ := by
  intro r hr h
  have hi : Function.Injective (fun n : ℕ ↦ 2*n+r) := by
    intro m n h
    dsimp at h
    omega
  have hh := (h.comp_injective hi).mul_left (3:ℝ)
  refine Real.not_summable_one_div_natCast
    (Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hh)
  have he : (2*n+r)%2 = r := by omega
  simp only [Function.comp_apply,harmonicTerm,Set.mem_univ,true_and,he,↓reduceIte]
  by_cases hn : n = 0
  · subst n
    simp
  have h₀ : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [←mul_div_assoc,div_le_div_iff₀ h₀ (by positivity)]
  have hw : (2*n+r:ℕ) ≤ 3*n := by omega
  push_cast
  norm_cast
  omega

theorem finite_parity (h : BothParities J) (hr : r < 2) (n : ℕ) (C : ℝ) :
    ∃ T : Finset ℕ, (∀ j ∈ T, j ∈ J ∧ j % 2 = r ∧ 0 < j ∧ n ≤ j) ∧
      C < ∑ j ∈ T, 1/(j:ℝ) := by
  let P := fun j : ℕ ↦ j ∈ J ∧ j % 2 = r ∧ 0 < j ∧ n ≤ j
  let f := fun j ↦ if P j then 1/(j:ℝ) else 0
  by_contra! hT
  have hs : Summable f := by
    apply summable_of_sum_le (c := C)
    · intro j
      dsimp [f]
      split <;> positivity
    intro V
    have hh := hT (V.filter P) (fun j hj ↦ (mem_filter.mp hj).2)
    simpa only [sum_filter] using hh
  refine h r hr (hs.congr_atTop ?_)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with j hj hj'
  simp [f,P,harmonicTerm,hj,show 0 < j from hj']

theorem eventual_positive (h : PositiveBound J) (hd : 0 < δ) :
    ∃ n : ℕ, ∀ j ≥ n, j ∈ J → ∀ᶠ x : ℝ in atTop,
      √(j:ℝ) * positiveCount x j < threshold + δ := by
  have he : (threshold:EReal) < ((threshold + δ:ℝ):EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  have hl := eventually_lt_of_limsup_lt (lt_of_le_of_lt (show limsup
    (fun j : ℕ ↦ limsup (fun x : ℝ ↦ ((√(j:ℝ) * positiveCount x j : ℝ) : EReal)) atTop)
      (atTop ⊓ 𝓟 J) ≤ (threshold:EReal) from h) he)
  rw [Filter.eventually_inf_principal] at hl
  obtain ⟨n,hn⟩ := eventually_atTop.1 hl
  refine ⟨n,fun j hj he ↦ ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hn j hj he)] with x hx
  exact EReal.coe_lt_coe_iff.mp hx

theorem parity_power (h : j % 2 = r) : (-1:ℝ)^j = (-1:ℝ)^r := by
  have he : j = 2*(j/2)+r := by omega
  calc
    _ = (-1:ℝ)^(2*(j/2)+r) := congrArg _ he
    _ = _ := by rw [pow_add,pow_mul]; simp

theorem eventual_side (hJ : BothParities J) (h : PositiveBound J) (hr : r < 2)
    (hd : 0 < δ) : ∀ᶠ x : ℝ in atTop, (-1:ℝ)^r * bias x < δ := by
  obtain ⟨C,hC⟩ := central_bound
  let e := threshold * δ / 2
  have he : 0 < e := by have := threshold_pos; unfold e; positivity
  obtain ⟨n,hn⟩ := eventual_positive h he
  obtain ⟨T,ht,ht'⟩ := finite_parity hJ hr n (C/e^2)
  have hy : ∀ᶠ x : ℝ in atTop, ∀ j ∈ T,
      √(j:ℝ) * positiveCount x j < threshold + e :=
    (eventually_all_finset T).mpr (fun j hj ↦ hn j (ht j hj).2.2.2 (ht j hj).1)
  filter_upwards [hC,hy,fixed_indices T (fun j hj ↦ (ht j hj).2.2.1)] with x hw hx hs
  by_contra! hδ
  have hb (j) (hj : j ∈ T) : centralError x j ≤ -e := by
    rw [centralError,parity_power (ht j hj).2.1]
    have hu := mul_le_mul_of_nonneg_left hδ threshold_pos.le
    have hg : e = threshold*δ/2 := rfl
    linarith [hx j hj]
  refine (not_le_of_gt ((div_lt_iff₀ (by positivity : 0 < e^2)).mp ht')) ?_
  rw [sum_mul]
  refine (sum_le_sum ?_).trans (hw T hs)
  intro j hj
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right
    (by nlinarith [hb j hj]) (Nat.cast_nonneg _)

theorem dyadic_chowla (hJ : BothParities J) (h : PositiveBound J) :
    Tendsto bias atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  filter_upwards [eventual_side hJ h (r := 0) (by decide) hδ,
    eventual_side hJ h (r := 1) (by decide) hδ] with x hp hn
  rw [Real.dist_eq,sub_zero,abs_lt]
  simp only [pow_zero,pow_one,one_mul,neg_mul] at hp hn
  constructor <;> linarith

end
end
end PolynomialVisits.Signs
