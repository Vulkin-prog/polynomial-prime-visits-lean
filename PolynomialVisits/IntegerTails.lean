module

public import PolynomialVisits.DiscrepancySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local discrepancy bound at actual projected levels, including the extreme tail -/

namespace PolynomialVisits.Valuations
open Finset Filter Real Polynomial Relative Matching
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] {P : ι → ℤ[X]} {s : ι → ℤ}
  {p k q a b z : ℕ} {u : ι → ℕ} {S T : Finset ℕ}
variable {v : ℕ → ι → ℕ} {d N K : ℕ} {f : ℕ → ℝ} {C c L u₀ σ X y : ℝ}
variable {u₁ γ : ℝ} {a₁ : T → ι → ℕ}
variable {M B : ℝ} {W : Finset ℕ} {w : ℕ → ι → ℕ}
variable {E : Finset ℕ}
variable {t r x : ℝ} {D : Type*} [AddCommGroup D]
variable {x₀ : ℕ × (W → ι → ℕ)}
variable {i j : ι}
variable {b₁ : Bool} {V : Finset (ι → ℕ)} {α θ η : ℝ}
variable {m : ι → Bool} {Y : ℕ → ℝ}

variable {A H₀ D₀ F J G : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {φ : (ι → ℤ) →+ (κ → ℤ)} {l : κ → ι → ℤ}
variable (H : Prescription P s (frozen L M) v N C σ L K (sieveParam L M))
    (R : Matched P s (conditioned P s N (frozen L M) v) (observed L M B))
    (hv : BoundedValues P s (conditioned P s N (frozen L M) v) L B)
    (hf : RateError P B F) (hd : Carrier P s d)
    (ha : 0 ≤ A) (hr : log d ≤ A*L)
    (hz : 3/2 ≤ cutAt (exp L) M) (hu : u₀ ≤ 2*t^2)
    (h₀ : onset ι C A B F ≤ t) (hφ : Lifts φ l) (ht : t ≤ M)
    (h₁ : sieveThreshold C (σ/2000) ≤ u₀) (h₂ : u₀ ≤ sieveParam L M)
    (hg : (64*C*(8*B+12))^2 ≤ u₀)
    (hT : band L M u₀ ⊆ observed L M B)
variable (ht₀ : sieveThreshold C (σ/2000) ≤ t^2)
  (hx : 0 ≤ x) (hx' : x ≤ t^2)

def middleCost (l : κ → ι → ℤ) (C σ B : ℝ) :=
  localFactor l C σ B *
    growthCost (Fintype.card ι + Fintype.card ι) (tailRate ι σ B) *
    expSeries (remainderRate (tailRate ι σ B))

def farCost (ι κ : Type*) [Fintype ι] [Fintype κ] (C σ B : ℝ) :=
  tailFactor ι C σ B * growthCost (Fintype.card κ) (tailRate ι σ B)

omit [DecidableEq ι] [DecidableEq κ] in
theorem middleCost_nonneg (l : κ → ι → ℤ) (hs : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ middleCost l C σ B := by
  have hc := tailRate_pos ι hs hb
  exact mul_nonneg (mul_nonneg (localFactor_nonneg ..) (growthCost_nonneg hc _))
    (expSeries_pos (remainderRate_pos hc)).le

theorem farCost_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] (hs : 0 < σ) (hb : 1 ≤ B) :
    0 ≤ farCost ι κ C σ B :=
  mul_nonneg (le_trans (by norm_num) (tailFactor_ge ..))
    (growthCost_nonneg (tailRate_pos ι hs hb) _)

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx in
theorem Prescription.short_slices (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧
        x ≤ discrepancy P s z ∧ discrepancy P s z ≤ t^2) ≤
      middleCost l C σ B * loss (tailRate ι σ B/2) x := by
  let S := (range (⌊t^2⌋₊+1)).filter (fun n : ℕ ↦ x ≤ (n:ℝ))
  let Z := fun n : ℕ ↦ fun z : ℕ × ListSpace ι (observed L M B) ↦
    integerLevel P s φ L M B t m z.1 = k ∧ discrepancy P s z = n
  let c := tailRate ι σ B
  let w := localFactor l C σ B *
    (growthCost (Fintype.card ι + Fintype.card ι) c * loss (c/2) x)
  have hc : 0 < c := tailRate_pos ι H.scale.positive hf.base
  have hw : 0 ≤ w := mul_nonneg (localFactor_nonneg ..)
    (mul_nonneg (growthCost_nonneg hc _) (exp_pos _).le)
  refine le_trans (mul_le_mul_of_nonneg_left
    ((R.weight.mono ?_).trans (R.weight.finite_union S Z))
    (by positivity : 0 ≤ √t ^ Fintype.card κ)) ?_
  · intro z hz'
    obtain ⟨n,hn⟩ := discrepancy_integer P s z
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (hn.ge.trans hz'.2.2))),hz'.2.1.trans hn.le⟩,hz'.1,hn⟩
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun n : ℕ ↦ w * exp (-(remainderRate c * n))) ?_) ?_
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn₁)
    exact H.exact_slice R hv hf hd ha hr hz h₀ hφ ht ht₀ (Nat.cast_nonneg n)
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (sq_nonneg t))) m k hx hn₂
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (expSeries_bound S (remainderRate_pos hc)) hw).trans_eq ?_
  unfold w c middleCost
  ring

include H hv hf hz h₀ ht hx hx' in
omit [DecidableEq ι] [DecidableEq κ] in
theorem Prescription.far_slices (κ : Type*) [Fintype κ] :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦ t^2 ≤ discrepancy P s z) ≤
      farCost ι κ C σ B * loss (tailRate ι σ B/2) x := by
  have h32 := (max_le_iff.mp h₀).1
  have he := H.dtail R hv hf.base (h32.trans ht) hz (sq_nonneg t)
    (by nlinarith : t^2 ≤ M^2)
  have hc := tailRate_pos ι H.scale.positive hf.base
  have hb : 0 ≤ tailFactor ι C σ B := le_trans (by norm_num) (tailFactor_ge ..)
  have hh : √t ≤ 2*(t^2)+1 := by
    refine le_trans (b := t) (le_of_sq_le_sq (by rw [sq_sqrt (by linarith)]; nlinarith)
      (by linarith)) (by nlinarith)
  have hf' := le_of_lt (remainderRate_pos hc)
  have ht' := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf' (sq_nonneg t)))
  refine (mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) hh _) he (R.weight.prob_nonneg _)
    (by positivity : 0 ≤ (2*t^2+1)^Fintype.card κ)).trans ?_
  rw [mul_left_comm,farCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((poly_loss hc hx hx' _).trans
    (mul_le_of_le_one_right (mul_nonneg (growthCost_nonneg hc _) (exp_pos _).le) ht')) hb

include H hv hf hd ha hr hz h₀ hφ ht ht₀ hx hx' in
/-- The arithmetic half of (tiltlocal) at `v = 0`. A single coupling
works for every lattice projection and every choice of counting convention. -/
theorem Prescription.integer_level (m : ι → Bool) (k : κ → ℤ) :
    √t ^ Fintype.card κ * prob R.plan.law (fun z ↦
        integerLevel P s φ L M B t m z.1 = k ∧ x ≤ discrepancy P s z) ≤
      (middleCost l C σ B + farCost ι κ C σ B) * loss (tailRate ι σ B/2) x := by
  have he := H.short_slices R hv hf hd ha hr hz h₀ hφ ht ht₀ hx m k
  have hf' := H.far_slices R hv hf hz h₀ ht hx hx' κ
  rw [add_mul]
  refine le_trans ?_ (add_le_add he hf')
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left (R.weight.union_le ?_) (by positivity)
  intro z h'
  exact (le_total (discrepancy P s z) (t^2)).imp_left fun hu' ↦ ⟨h'.1,h'.2,hu'⟩

end
end
end PolynomialVisits.Valuations
