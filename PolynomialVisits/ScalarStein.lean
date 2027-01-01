module

public import PolynomialVisits.SmallSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two first differences of the signed density on the nonnegative lattice -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : Unit → ℤ[X]} {s : Unit → ℤ} {v : ℕ → Unit → ℕ}
    {L M B H σ₀ A : ℝ} {N : ℕ} {m : Unit → Bool}

def previous (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => u k

def firstDiff (u : ℕ → ℂ) (k : ℕ) := previous u k - u k

def firstStein (t : ℝ) (u : ℕ → ℂ) (k : ℕ) :=
  (((k:ℝ)+1)/t : ℝ) * u (k+1) - u k

def DifferenceBounds (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (b : ℝ) (S : Finset ℕ) (Q R : ℝ) :=
  ∀ F : ℕ → ℂ, (∀ a ∈ E, ‖F a‖ ≤ 1) →
    (∀ j ∈ S, Summable (firstDiff (discrepancy E Z b F j)) ∧
      Summable (firstStein (b*j) (density E Z F j))) ∧
    (∑ j ∈ S, variationNorm (firstDiff (discrepancy E Z b F j))^2 ≤ Q) ∧
    ∑ j ∈ S, variationNorm (firstStein (b*j) (density E Z F j))^2 ≤ R

theorem scalar_step (k : ℕ) : scalar k + stepAt () = scalar (k+1) := by
  ext i
  cases i
  simp [scalar,stepAt]

theorem density_scalar (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j k : ℕ) :
    weightedDensity P s E L B 0 m F j (scalar k) = density E (counts P s L B m) F j k := by
  simp only [weightedDensity,density,vector_count]

theorem stein_scalar (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j k : ℕ) :
    stein () (targetRate P j ()) (weightedDensity P s E L B 0 m F j) (scalar k) =
      firstStein (multiplicity P ()*j) (density E (counts P s L B m) F j) k := by
  rw [stein,firstStein,scalar_step,density_scalar,density_scalar,targetRate_real]
  simp [scalar]

theorem delta_scalar (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j k : ℕ) :
    delta () (weightedError P s E L B 0 m F j) (scalar k) =
      firstDiff (discrepancy E (counts P s L B m) (multiplicity P ()) F j) k := by
  rw [delta,firstDiff,weighted_scalar,←show stepAt () = Pi.single () 1 from rfl]
  cases k with
  | succ k =>
    rw [previous,show scalar (k+1)-stepAt () = scalar k by rw [←scalar_step,add_sub_cancel_right],
      weighted_scalar]
  | zero =>
    rw [previous]
    congr 1
    let x := scalar 0 - stepAt ()
    have hx : x () = -1 := by simp [x,scalar,stepAt]
    have hn : x ∉ Set.range (asInt (ι := Unit)) := by
      rintro ⟨y,hy⟩
      have hh := congrFun hy ()
      rw [hx,asInt] at hh
      omega
    have hh (n : ℕ) : vector P s L B ((j:ℝ)+0) m n ≠ x := by
      rw [vector_eq]
      exact fun he ↦ hn ⟨_,he⟩
    change weightedError _ _ _ _ _ _ _ _ _ x = _
    rw [weightedError,qC_outside _ _ hn,complexMean,sum_eq_zero
      (fun n _ ↦ ite_eq_right (hh n)),zero_div]
    ring

theorem push_id (u : (Unit → ℤ) → ℂ) : pushMass identity u = u := by
  funext k
  let y : identity ⁻¹' ({k} : Set (Unit → ℤ)) := ⟨k,rfl⟩
  rw [pushMass,tsum_eq_single y]
  intro x hx
  exact False.elim (hx (Subtype.ext x.property))

theorem restrict_cost {u : (Unit → ℤ) → ℂ} {v : ℕ → ℂ}
    (hu : Summable u) (hv : ∀ k, u (scalar k) = v k) (t : ℝ) (ht : 0 ≤ t) :
    Summable v ∧ variationNorm v ^ 2 ≤ lawCost t (pushMass identity u) := by
  have hi : Function.Injective scalar := fun _ _ h ↦ Int.ofNat_injective (congrFun h ())
  have hs : Summable v := (hu.comp_injective hi).congr hv
  refine ⟨hs,?_⟩
  rw [push_id,lawCost]
  exact (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
    (Summable.tsum_le_tsum_of_inj scalar hi (fun _ _ ↦ norm_nonneg _)
      (fun k ↦ (congrArg norm (hv k)).ge) hs.norm hu.norm) 2).trans
    (le_add_of_nonneg_right (mul_nonneg ht (tsum_nonneg fun _ ↦ sq_nonneg _)))

theorem difference_of_stein (h : SteinOn P s E L B 0 m identity S Q R) :
    DifferenceBounds E (counts P s L B m) (multiplicity P ()) S Q R := by
  intro F hF
  have hh := h F hF ()
  dsimp only at hh
  have hv (j : ℕ) : 0 ≤ atomScale (Fintype.card Unit) j := by unfold atomScale; positivity
  have he (j) (hj : j ∈ S) :=
    restrict_cost (hh.1 j hj).1 (delta_scalar P s E L B m F j) _ (hv j)
  have hg (j) (hj : j ∈ S) :=
    restrict_cost (hh.1 j hj).2 (stein_scalar P s E L B m F j) _ (hv j)
  exact ⟨fun j hj ↦ ⟨(he j hj).1,(hg j hj).1⟩,
    (sum_le_sum fun j hj ↦ (he j hj).2).trans hh.2.1,
    (sum_le_sum fun j hj ↦ (hg j hj).2).trans hh.2.2⟩

theorem reindex_differences {x : ℝ} {Y : ℕ → ℕ → ℕ}
    (hy : ∀ j, ∀ n ∈ range (dyad x).card, Y j n = Z j (origin x n))
    (h : DifferenceBounds (range (dyad x).card) Y b S Q R) :
    DifferenceBounds (dyad x) Z b S Q R := by
  intro F hF
  have hh := h (F ∘ origin x) (fun n hn ↦ hF _ (in_interval hn))
  have hd (j) : density (range (dyad x).card) Y (F ∘ origin x) j =
      density (dyad x) Z F j := funext (reindex_density hy F j)
  have he (j) : discrepancy (range (dyad x).card) Y b (F ∘ origin x) j =
      discrepancy (dyad x) Z b F j := by
    funext k
    rw [discrepancy,discrepancy,reindex x F,hd]
  simp_rw [he,hd] at hh
  exact hh

theorem dyadic_differences {P : ℤ[X]} (hP : Regular P) : ∃ Q R : ℝ, ∀ᶠ x : ℝ in atTop,
    DifferenceBounds (dyad x) (largeCount P x) (factorCount P) (indices x) Q R := by
  obtain ⟨B,hB,h⟩ := eventual_setting hP.ne
  have hi : Function.Surjective identity := fun x ↦ ⟨x,rfl⟩
  obtain ⟨Q,R,T,hc⟩ := stein_law hP.family (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 1/2) hB hi 0
  refine ⟨Q,R,?_⟩
  filter_upwards [h,eventually_time T,tendsto_log_atTop.eventually hc,eventually_gt_atTop 0]
    with x hx ht hu h0
  have hd : Carrier (singlePoly P) (shiftsAt x) 1 :=
    ⟨one_ne_zero,fun _ _ _ _ i j _ _ ↦ Subsingleton.elim i j⟩
  have hh := hu hx.1 ht.1 le_rfl zero_le_one (by simpa using ht.2 :
    (⌊log (log x)⌋₊:ℝ)+0 ≤ lastTime x) (show indices x ⊆ Icc 1 ⌊log (log x)⌋₊ from Subset.rfl)
    (fun _ _ ↦ Or.inr ⟨1,hd,by simp⟩) (fun _ ↦ true)
  rw [hx.2.1] at hh
  exact reindex_differences (fun j _ hn ↦ translated_count h0 hx.2.2.1 j hn)
    (difference_of_stein hh)

end
end
end PolynomialVisits.Signs
