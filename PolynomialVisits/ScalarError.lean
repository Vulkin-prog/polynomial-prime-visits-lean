module

public import PolynomialVisits.ScalarLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing both weighted bounds to the nonnegative scalar lattice -/

namespace PolynomialVisits.Signs
open Finset Filter Real Polynomial Valuations
open scoped Classical Topology NNReal

@[expose] public section
noncomputable section

variable {E S : Finset ℕ} {j k n : ℕ} {b t Q R : ℝ} {F W f : ℕ → ℂ}
  {Z : ℕ → ℕ → ℕ} {σ : ℕ → ℕ → Bool} {ε : Bool}
variable {P : Unit → ℤ[X]} {s : Unit → ℤ} {v : ℕ → Unit → ℕ}
    {L M B H σ₀ A : ℝ} {N : ℕ} {m : Unit → Bool}

theorem density_sum (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (F : ℕ → ℂ) (j : ℕ) :
    Summable (density E Z F j) := by
  refine summable_of_ne_finset_zero (s := E.image (Z j)) fun k hk ↦ ?_
  have h (x) (hx : x ∈ E) : Z j x ≠ k := fun he ↦ hk (mem_image.mpr ⟨x,hx,he⟩)
  rw [density,complexMean,sum_eq_zero (fun x hx ↦ ite_eq_right (h x hx)),zero_div]

theorem mass_sum (t : ℝ) : Summable (mass t) := by
  unfold mass
  simpa only [mul_div_assoc] using (summable_pow_div_factorial t).mul_left (exp (-t))

theorem discrepancy_sum (E : Finset ℕ) (Z : ℕ → ℕ → ℕ) (b : ℝ) (F : ℕ → ℂ) (j : ℕ) :
    Summable (discrepancy E Z b F j) :=
  by
  have hm : Summable (fun k ↦ (mass (b*j) k:ℂ)) := by
    apply Summable.of_norm
    simpa only [Complex.norm_real] using (mass_sum (b*j)).norm
  exact (density_sum E Z F j).sub (hm.mul_left _)

def counts (P : Unit → ℤ[X]) (s : Unit → ℤ) (L B : ℝ) (m : Unit → Bool)
    (j x : ℕ) := raw P s L B j m x ()

theorem vector_count (P : Unit → ℤ[X]) (s : Unit → ℤ) (L B : ℝ)
    (m : Unit → Bool) (j k x : ℕ) :
    vector P s L B ((j:ℝ)+0) m x = scalar k ↔ counts P s L B m j x = k := by
  simp [vector_eq,counts,scalar,asInt,funext_iff]
  exact ⟨fun h ↦ h (),fun h _ ↦ h⟩

theorem gap_scalar (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (hj : 0 < j) (k : ℕ) :
    testedGap P s E L B 0 m identity F j (scalar k) =
      localError E (counts P s L B m) (multiplicity P ()) F j k := by
  have he : multiplicity P = fun _ ↦ multiplicity P () := rfl
  rw [testedGap,he,scalar_normal _ hj,weightedFreq]
  simp only [Fintype.card_unit,atomScale,pow_one,localError,density,identity,
    AddMonoidHom.id_apply,vector_count]

theorem gap_bounded (P : Unit → ℤ[X]) (s : Unit → ℤ) (L B : ℝ)
    (m : Unit → Bool) (hf : ∀ a ∈ E, ‖F a‖ ≤ 1) (hj : 0 < j) :
    BddAbove (Set.range fun y ↦ ‖testedGap P s E L B 0 m identity F j y‖^2) := by
  refine ⟨(√(j:ℝ)+1/√(2*π*multiplicity P ()))^2,?_⟩
  rintro _ ⟨k,rfl⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [testedGap]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,Fintype.card_unit,atomScale,pow_one,abs_of_nonneg (sqrt_nonneg _)]
  refine add_le_add (mul_le_of_le_one_right (sqrt_nonneg _) (mean_le fun x hx ↦ ?_))
    (le_trans (mul_le_of_le_one_right (abs_nonneg _) (mean_le hf))
      (normal_bound (show 0 ≤ multiplicity P () by unfold multiplicity; positivity) hj k))
  split
  · exact hf x hx
  simp

theorem weighted_scalar (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j k : ℕ) :
    weightedError P s E L B 0 m F j (scalar k) =
      discrepancy E (counts P s L B m) (multiplicity P ()) F j k := by
  rw [weightedError,scalar_poisson,targetRate_real]
  simp only [discrepancy,density,vector_count]

theorem weighted_summable (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j : ℕ) :
    Summable (weightedError P s E L B 0 m F j) := by
  refine Summable.sub ?_ ((qC_sum (targetRate P j)).mul_left (complexMean E F))
  refine summable_of_ne_finset_zero (s := E.image (vector P s L B (j+0) m)) fun k hk ↦ ?_
  simp only [complexMean]
  rw [sum_eq_zero (fun x hx ↦ ite_eq_right (fun he ↦ hk (mem_image.mpr ⟨x,hx,he⟩))),zero_div]

theorem scalar_variation (P : Unit → ℤ[X]) (s : Unit → ℤ) (E : Finset ℕ) (L B : ℝ)
    (m : Unit → Bool) (F : ℕ → ℂ) (j : ℕ) :
    variationNorm (discrepancy E (counts P s L B m) (multiplicity P ()) F j) ≤
      variationNorm (weightedError P s E L B 0 m F j) := by
  have hi : Function.Injective scalar := fun _ _ h ↦ Int.ofNat_injective (congrFun h ())
  exact Summable.tsum_le_tsum_of_inj scalar hi (fun _ _ ↦ norm_nonneg _)
    (fun k ↦ (congrArg norm (weighted_scalar P s E L B m F j k)).ge)
    (discrepancy_sum ..).norm (weighted_summable ..).norm

theorem of_local {Y : ℝ} (h : LocalOn P s E L B 0 m identity S Y R)
    (hs : ∀ j ∈ S, 0 < j)
    (ht : ∀ F : ℕ → ℂ, (∀ a ∈ E, ‖F a‖ ≤ 1) →
      ∑ j ∈ S, variationNorm (weightedError P s E L B 0 m F j)^2 / (j:ℝ) ≤ Q) :
    Controls E (counts P s L B m) (multiplicity P ()) S Q (2 * R) := by
  intro F hf
  constructor
  · exact le_trans (sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _)
        (scalar_variation P s E L B m F j) 2) (Nat.cast_nonneg _)) (ht F hf)
  let a := fun j ↦ ⨆ y, ‖testedGap P s E L B 0 m identity F j y‖^2
  have he (j) (hj : j ∈ S) (k) :
      ‖localError E (counts P s L B m) (multiplicity P ()) F j k‖^2 ≤ a j := by
    rw [←gap_scalar _ _ _ _ _ _ _ (hs _ hj)]
    exact le_ciSup (gap_bounded _ _ _ _ _ hf (hs _ hj)) (scalar k)
  refine ⟨a,he,?_⟩
  have hh := h.2 F hf
  rw [Fintype.card_unit] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [←mul_assoc]
  exact (le_of_eq (by ring : a j / (j:ℝ) = 1/(j:ℝ) * a j)).trans
    (mul_le_mul_of_nonneg_right (harmonic_weight (hs j hj)) ((sq_nonneg _).trans (he j hj 0)))

theorem controls (hP : Family P) (hH : 0 ≤ H) (hσ : 0 < σ₀) (hB : 1 ≤ B) :
    ∃ Q R T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {s v N M}, Setting P s v N H σ₀ B L M → T ≤ M →
      ∀ {n : ℕ} {S : Finset ℕ}, (n:ℝ) ≤ M → S ⊆ Icc 1 n →
      ∀ m : Unit → Bool, Controls (conditioned P s N (frozen L M) v)
        (counts P s L B m) (multiplicity P ()) S Q R := by
  obtain ⟨Q,T,hq⟩ := weightedtv hP hH hσ hB
  have hi : Function.Surjective identity := fun x ↦ ⟨x,rfl⟩
  obtain ⟨Y,R,T',hr⟩ := local_laws hP hH hσ hB hi (by simp)
  refine ⟨Q,2*R,max T T',?_⟩
  filter_upwards [hq,hr] with L hq hr
  intro s v N M h ht n S hn hs m
  have ht' := max_le_iff.mp ht
  have hm : (n:ℝ)+0 ≤ M := by simpa
  exact of_local (hr h ht'.2 le_rfl zero_le_one hm hs m)
    (fun _ hj ↦ (mem_Icc.mp (hs hj)).1)
    (hq h ht'.1 le_rfl zero_le_one hm hs m)

end
end
end PolynomialVisits.Signs
