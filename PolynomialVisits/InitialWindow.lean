module

public import PolynomialVisits.ShortArithmetic
public import PolynomialVisits.GaussianShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds through the initial cutoffs -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks
open Filter Polynomial MeasureTheory ProbabilityTheory Relative Matching Valuations
open scoped Topology NNReal

universe u v w

variable {I : Type v} [Fintype I] {J : I → Type u} [∀ i, Fintype (J i)]
    {P : ∀ i, J i → ℤ[X]} {s : ∀ i, J i → ℤ} {v₀ : ∀ i, ℕ → J i → ℕ}
    {N : I → ℕ} {m : ∀ i, J i → Bool}
    {L M B H σ α F A t : ℝ} {S : Finset ℕ} {a n h j : ℕ}
    {κ : Type w} [Fintype κ] {φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)}
variable {c : Constants I} (D : Prepared P s v₀ N H σ B L M c)
    (G : Coupling P s v₀ N L M B)

variable {φ₁ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)}
  {l₁ : Unit → (Σ i, J i) → ℤ} {T : ℝ} {i j : ℕ}

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {C U V R Q : ℝ} {k : ℕ → ℤ} {b : ℤ}

omit [Fintype I] [∀ i, Fintype (J i)] [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem scalarMean_le (Z : Finset (I → ℕ)) (F : (I → ℕ) → ℂ) (hf : ∀ a ∈ Z, ‖F a‖ ≤ 1) :
    ‖sampleMean Z F‖ ≤ 1 := by
  rw [sampleMean,norm_div,Complex.norm_natCast]
  rcases Z.eq_empty_or_nonempty with he|he
  · simp [he]
  refine (div_le_iff₀ (by exact_mod_cast he.card_pos : 0 < (Z.card:ℝ))).mpr ?_
  exact (norm_sum_le _ _).trans ((sum_le_sum hf).trans_eq (by simp))

omit [DecidableEq I] [∀ i, DecidableEq (J i)] [Fintype I] [∀ i, Fintype (J i)] in
theorem scalarMass_le (P : ∀ i, J i → ℤ[X]) (s : ∀ i, J i → ℤ)
    (Z : Finset (I → ℕ)) (L B t : ℝ) (m : ∀ i, J i → Bool)
    (φ : ((Σ i, J i) → ℤ) →+ (Unit → ℤ)) (u : ℤ) :
    |scalarMass P s Z L B t m φ u| ≤ 1 := by
  rw [scalarMass,abs_div,show |(Z.card:ℝ)| = (Z.card:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  rcases Z.eq_empty_or_nonempty with he|he
  · simp [he]
  rw [div_le_iff₀ (by exact_mod_cast he.card_pos : 0 < (Z.card:ℝ))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun x _ ↦ ?_).trans_eq (by simp)
  split <;> simp

theorem scalarProfile_le (hv : (diffusion φ₁ (slopes P)).PosDef) (t : ℝ) (x : ℤ) :
    |normalProfile φ₁ (slopes P) t (Short.plain x)| ≤ Occupation.center (diffusion φ₁ (slopes P)) := by
  let V := diffusion φ₁ (slopes P)
  let w := modelOffset φ₁ (slopes P) t (Short.plain x)
  have he : normalProfile φ₁ (slopes P) t (Short.plain x) =
      Occupation.rho V w * Occupation.center V := by
    rw [Occupation.center_eq,Occupation.rho,Occupation.gaussianEnergy,←neg_div,mul_one_div]
    rfl
  have hh := Occupation.center_pos hv
  rw [he,abs_of_pos (mul_pos (Occupation.rho_pos ..) hh)]
  exact mul_le_of_le_one_left hh.le (Occupation.rho_le hv w)

theorem initial_sum (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T ≤ R)
    {f : ℕ → ℝ} (hf : ∀ i, i < n → f i ≤ Q) (hq : 0 ≤ Q)
    (hu : Q*√R ≤ U) : ∑ i ∈ range n, f i ≤ U*n*Short.rate n := by
  have hh : 1 ≤ √R*Short.rate n := by
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [←mul_inv_cancel₀ (sqrt_pos_of_pos hp).ne']
    exact mul_le_mul (sqrt_le_sqrt (ht.trans ht')) (Short.level_le_rate hn) (by positivity)
      (sqrt_nonneg _)
  have hm := sum_le_sum (s := range n) fun i hi ↦ hf i (mem_range.mp hi)
  rw [sum_const,nsmul_eq_mul,card_range] at hm
  have hg := (le_mul_of_one_le_right hq hh).trans (by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Short.rate_pos hn).le :
    Q*(√R*Short.rate n) ≤ U*Short.rate n)
  exact hm.trans ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)).trans_eq (by ring))

theorem ShortEstimates.initial (hn : 1 ≤ n) (ht : (n:ℝ) ≤ T) (ht' : T ≤ R)
    (hv : (diffusion φ₁ (slopes P)).PosDef)
    (hu : (√(2*R)+Occupation.center (diffusion φ₁ (slopes P)))*√R ≤ U)
    (hv' : (√(2*R)*2)*√R ≤ V) (Z : Finset (I → ℕ)) (k : ℕ → ℤ) (b : ℤ)
    (s : ∀ i, J i → ℤ) (L B : ℝ) (m : ∀ i, J i → Bool) :
    ShortEstimates P s Z L B T n m φ₁ k b U V := by
  have hh (i : ℕ) (hi : i < n) : √(T+i) ≤ √(2*R) :=
    sqrt_le_sqrt (by linarith [(Nat.cast_le.mpr hi.le : (i:ℝ) ≤ n)])
  have he := Occupation.center_pos hv
  constructor
  · refine initial_sum hn ht ht' (fun i hi ↦ ?_) ?_ hu
    case refine_2 => positivity
    refine (abs_sub _ _).trans (add_le_add ?_ (scalarProfile_le hv _ _))
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) (scalarMass_le ..)).trans (hh i hi)
  intro f hf
  have hl (t : ℝ) (x : ℤ) : ‖scalarMean P s Z L B t m φ₁ f x‖ ≤ 1 := by
    refine scalarMean_le _ _ fun a ha ↦ ?_
    split
    · exact hf a ha
    simp
  refine initial_sum hn ht ht' (fun i hi ↦ ?_) ?_ hv'
  case refine_2 => positivity
  exact mul_le_mul (hh i hi)
    ((norm_sub_le ..).trans ((add_le_add (hl ..) (hl ..)).trans_eq (by norm_num)))
    (norm_nonneg _) (sqrt_nonneg _)

theorem ShortEstimates.increase {Z : Finset (I → ℕ)}
    (h : ShortEstimates P s Z L B T n m φ₁ k b U V) (hn : 1 ≤ n) (hU : U ≤ R) (hV : V ≤ Q) :
    ShortEstimates P s Z L B T n m φ₁ k b R Q := by
  have hh {a b : ℝ} (ha : a ≤ b) : a*n*Short.rate n ≤ b*n*Short.rate n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)) (Short.rate_pos hn).le
  exact ⟨h.1.trans (hh hU),fun f hf ↦ (h.2 f hf).trans (hh hV)⟩

end Blocks

end
end
end PolynomialVisits
