module

public import PolynomialVisits.MeanTilt
public import PolynomialVisits.CubicError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compact subsets of the enlarged real moment domain -/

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

variable [DecidableEq I] [∀ i, DecidableEq (J i)]
  {R δ q ρ : ℝ} {y : κ → ℝ} {θ : (Σ i, J i) → ℝ} {p₀ : ℕ}

def Domain (σ B : ℝ) (p₀ : ℕ) (m : ∀ i, J i → Bool) (θ : (Σ i, J i) → ℝ) :=
  lambdaPlus (joinBlocks m) θ < log p₀ ∧
  ∀ i, amplification (J i) σ B * lambdaPlus (m i) (sectionAt θ i) < log p₀

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem lambda_continuous {ι : Type*} [Fintype ι] (m : ι → Bool)
    {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ι → ℝ}
    (hf : ∀ i, ContinuousOn (fun x ↦ f x i) K) :
    ContinuousOn (fun x ↦ lambdaPlus m (f x)) K := by
  refine continuousOn_finsetSum _ (fun i _ ↦ ?_)
  by_cases hm : m i
  · simpa only [hm,ite_true] using (hf i).sup (continuousOn_const (c := (0:ℝ)))
  simp [hm,continuousOn_const]

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem common_ceiling {X E : Type*} [TopologicalSpace X] [Fintype E] [Nonempty E]
    {K : Set X} (hK : IsCompact K) (hp : 0 < A) {f : E → X → ℝ}
    (hf : ∀ i, ContinuousOn (f i) K) (hb : ∀ i, ∀ x ∈ K, f i x < A) :
    ∃ a : ℝ, 0 ≤ a ∧ a < A ∧ ∀ i, ∀ x ∈ K, f i x ≤ a := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨0,le_rfl,hp,by simp [h]⟩
  choose x hx hb' using fun i ↦ hK.exists_isMaxOn h (hf i)
  let g (i : E) := f i (x i)
  exact ⟨max 0 (univ.sup' univ_nonempty g),le_max_left ..,
    max_lt hp ((sup'_lt_iff _).mpr fun i _ ↦ hb i _ (hx i)),
    fun i y hy ↦ (hb' i hy).trans ((le_sup' g (mem_univ i)).trans (le_max_right ..))⟩

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem uniform_price {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hp : p₀.Prime) {f : X → (Σ i, J i) → ℝ}
    (hf : ∀ i, ContinuousOn (fun x ↦ f x i) K)
    (hd : ∀ x ∈ K, Domain σ B p₀ m (f x)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < log p₀ ∧ ∀ x ∈ K, lambdaPlus (joinBlocks m) (f x) ≤ a ∧
      ∀ i, amplification (J i) σ B * lambdaPlus (m i) (sectionAt (f x) i) ≤ a := by
  let g : Option I → X → ℝ
    | none => fun x ↦ lambdaPlus (joinBlocks m) (f x)
    | some i => fun x ↦ amplification (J i) σ B * lambdaPlus (m i) (sectionAt (f x) i)
  have hc : ∀ i, ContinuousOn (g i) K := by
    rintro (_|i)
    · exact lambda_continuous _ hf
    exact continuousOn_const.mul (lambda_continuous (m i) (f := fun x ↦ sectionAt (f x) i)
      (fun j ↦ hf ⟨i,j⟩))
  have hb : ∀ i, ∀ x ∈ K, g i x < log p₀ := by
    rintro (_|i) x hx
    · exact (hd x hx).1
    exact (hd x hx).2 i
  obtain ⟨a,ha,ha',h⟩ := common_ceiling hK (log_pos (by exact_mod_cast hp.one_lt)) hc hb
  exact ⟨a,ha,ha',fun x hx ↦ ⟨h none x hx,fun i ↦ h (some i) x hx⟩⟩

theorem angle_radius (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ)) (y : κ → ℝ) :
    tiltRadius (angle φ y) ≤ (∑ i, columnSize φ i) * ‖y‖ := by
  rw [tiltRadius,sum_mul]
  exact sum_le_sum fun i _ ↦ angle_le φ y i

theorem compact_deeper (φ : ((Σ i, J i) → ℤ) →+ (κ → ℤ))
    {K : Set (κ → ℝ)} (hK : IsCompact K) (hp : p₀.Prime)
    (hd : ∀ y ∈ K, Domain σ B p₀ m (angle φ y)) :
    ∃ R δ A q ρ : ℝ, 0 ≤ R ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 1 < q ∧
      ∀ L t, InRange p₀ L t → ∀ y ∈ K,
        Deeper L t σ B m (angle φ y) R δ A q ρ := by
  have hc : ∀ i, ContinuousOn (fun y ↦ angle φ y i) K :=
    fun i ↦ continuousOn_finsetSum _ fun j _ ↦
      continuousOn_const.mul (continuous_apply j).continuousOn
  obtain ⟨a,ha,ha',h⟩ := uniform_price hK hp hc hd
  obtain ⟨A,hA,hA'⟩ := exists_between ha'
  let q := (A+1)/(a+1)
  have hq : 1 < q := (one_lt_div (by positivity : 0 < a+1)).mpr (by linarith)
  have hq₀ := zero_lt_one.trans hq
  have hqa : q*a ≤ A := by
    have hh : q*(a+1) = A+1 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_finsetSum univ fun i _ ↦ (hc i).abs)
  obtain ⟨δ,hδ,hw,hg⟩ := inside_uniform (ι := Σ i, J i) hp hA'
  have hp' : (0:ℝ) < p₀ := Nat.cast_pos.mpr hp.pos
  refine ⟨|R|,δ,A,q,exp A/p₀,abs_nonneg _,hδ,hw,hq,fun L t hpL y hy ↦ ?_⟩
  have hr : tiltRadius (angle φ y) ≤ |R| :=
    (le_abs_self _).trans ((show |tiltRadius (angle φ y)| ≤ R by
      simpa only [Real.norm_eq_abs,tiltRadius] using hR y hy).trans (le_abs_self _))
  have hl := h y hy
  refine ⟨hg L t _ _ _ hpL hr (hl.1.trans hA.le),hq,hg L t _ _ _ hpL ?_ ?_,?_,
    (div_lt_one hp').mpr ((lt_log_iff_exp_lt hp').mp hA'),fun p hm ↦ ?_⟩
  · rw [radius_smul hq₀.le]
    exact mul_le_mul_of_nonneg_left hr hq₀.le
  · rw [lambda_smul hq₀.le]
    exact (mul_le_mul_of_nonneg_left hl.1 hq₀.le).trans hqa
  · intro i
    change amplification (J i) σ B * lambdaPlus (m i) (q • sectionAt (angle φ y) i) ≤ A
    rw [lambda_smul hq₀.le,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hl.2 i) hq₀.le).trans hqa
  exact div_le_div_of_nonneg_left (exp_pos _).le hp'
    (Nat.cast_le.mpr (hpL p (mem_observed.mp hm).1 (mem_observed.mp hm).2.1))

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem card_row (J : I → Type*) [∀ i, Fintype (J i)] (i : I) :
    (Fintype.card (J i) : ℝ) ≤ Fintype.card (Σ i, J i) :=
  Nat.cast_le.mpr (Fintype.card_le_of_injective (fun j ↦ Sigma.mk i j) sigma_mk_injective)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem domain_of_amplified (hσ : 0 < σ) (hB : 1 ≤ B)
    (h : amplification (Σ i, J i) σ B * lambdaPlus (joinBlocks m) θ < log p₀) :
    Domain σ B p₀ m θ := by
  have hg := one_amplification (Σ i, J i) σ B
  refine ⟨lt_of_le_of_lt (le_mul_of_one_le_left (lambda_bounds ..).1 hg) h,fun i ↦ ?_⟩
  apply lt_of_le_of_lt _ h
  refine mul_le_mul ?_ ?_ (lambda_bounds ..).1 (zero_le_one.trans hg)
  · apply max_le_max le_rfl
    gcongr
    exact Nat.cast_le (α := ℝ) |>.mp (card_row J i)
  rw [lambdaPlus,lambdaPlus,Fintype.sum_sigma]
  exact single_le_sum (f := fun j ↦ lambdaPlus (m j) (sectionAt θ j))
    (fun _ _ ↦ (lambda_bounds ..).1) (mem_univ i)

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
/-- The factor 4 here replaces the factor 16 in the scalar sufficient condition. -/
theorem four_suffices (hσ : 0 < σ) (hs : σ ≤ 1) (hB : 1 ≤ B)
    (h : lambdaPlus (joinBlocks m) θ <
      σ / (4 * Fintype.card (Σ i, J i) * B) * log p₀) :
    Domain σ B p₀ m θ := by
  apply domain_of_amplified hσ hB
  have hn : (1:ℝ) ≤ Fintype.card (Σ i, J i) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Σ i, J i)) with he|he
    · simp [he] at h
      exact False.elim (not_lt.mpr (lambda_bounds _ θ).1 h)
    exact_mod_cast he
  have hd : σ ≤ 4 * Fintype.card (Σ i, J i) * B := by
    nlinarith [one_le_mul_of_one_le_of_one_le hn hB]
  rw [amplification,max_eq_right ((one_le_div hσ).mpr hd)]
  have he := hσ.trans_le hd
  rw [div_mul_eq_mul_div,lt_div_iff₀ he] at h
  rw [div_mul_eq_mul_div,div_lt_iff₀ hσ]
  linarith

omit [DecidableEq I] [∀ i, DecidableEq (J i)] in
theorem sixteen_suffices (hσ : 0 < σ) (hs : σ ≤ 1) (hB : 1 ≤ B) (hp : p₀.Prime)
    (h : lambdaPlus (joinBlocks m) θ <
      σ / (16 * Fintype.card (Σ i, J i) * B) * log p₀) :
    Domain σ B p₀ m θ := by
  apply four_suffices hσ hs hB
  have hb₀ := zero_lt_one.trans_le hB
  refine lt_of_lt_of_le h (mul_le_mul_of_nonneg_right ?_
    (log_nonneg (by exact_mod_cast hp.pos)))
  rcases Nat.eq_zero_or_pos (Fintype.card (Σ i, J i)) with he|he
  · simp [he]
  apply div_le_div_of_nonneg_left hσ.le (by positivity)
  gcongr
  norm_num

end Blocks

end
end
end PolynomialVisits
