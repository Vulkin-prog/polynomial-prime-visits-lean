module

public import PolynomialVisits.RecordWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic integration of an ordered word of visits -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open MeasureTheory Filter
open scoped Topology
variable {ι : Type*} {H : ℝ} {h : ι → ℝ → ℝ} {q T : ℕ} {x : Fin q → ℝ}
variable {D : ι → ι → ℝ} {c : ι → ℝ} {b : Fin q → ι}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ}
    {A : Finset ℝ} {p : ι → ℝ → κ → ℝ}
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {U : ℕ → S → κ → ℤ}
    {d : ι → ℕ → κ → ℤ} {g : Fin q → ℕ}
    {m : κ → ℝ} {K R C : ℝ}

def scaledWord (ν : Measure S) (U : ℕ → S → κ → ℤ) (d : ι → ℕ → κ → ℤ)
    (w : ι → ℕ → ℝ) (b : Fin q → ι) (g : Fin q → ℕ) :=
  ∏ i, atomScale 2 (g i) * stepWord ν U d w b g i

omit [DecidableEq κ] [Fintype κ] in
theorem scaledWord_sum (ν : Measure S) (U : ℕ → S → κ → ℤ) (d : ι → ℕ → κ → ℤ)
    (w : ι → ℕ → ℝ) (b : Fin q → ι) (T : ℕ) :
    sumOnGaps 2 T (scaledWord ν U d w b) =
      ∑ g ∈ simplex q T, ∏ i, stepWord ν U d w b g i := by
  refine sum_congr rfl fun g hg ↦ ?_
  rw [scaledWord,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hp := scale_pos_time (d := 2) ((mem_simplex.mp hg).1 i)
  field_simp

theorem scaledWord_bound (hd : Fintype.card κ = 2) (hw : GaussianWalk ν T U m V K C)
    (d : ι → ℕ → κ → ℤ) (hh : Probe h H) (b : Fin q → ι) (hg : g ∈ simplex q T) :
    |scaledWord ν U d (readout h T) b g| ≤ (H * |K|)^q := by
  have he (i : Fin q) : |atomScale 2 (g i) * stepWord ν U d (readout h T) b g i| ≤ H*|K| := by
    obtain ⟨hl,hu,he⟩ := gap_endpoints hg i
    have hr := hh.bounds T (b i) _ (mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hl,hu⟩)
    simp only [stepWord]
    rw [mul_left_comm,abs_mul,abs_of_nonneg hr.1,stepChance,
      abs_of_nonneg (mul_nonneg (atomScale_nonneg ..) (hit_nonneg ..))]
    refine mul_le_mul hr.2 ?_ (mul_nonneg (atomScale_nonneg ..) (hit_nonneg ..)) hh.size
    rw [← he,← hd]
    exact (hw.peak hl hu _).trans (le_abs_self K)
  rw [scaledWord,abs_prod]
  simpa using prod_le_prod₀ (s := univ) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ he i)

variable {α : Type*} {f : Filter α} {n : α → ℕ} {Ω : α → Type*}
    [∀ z, MeasurableSpace (Ω z)] {μ : ∀ z, Measure (Ω z)}
    {Y : ∀ z, ℕ → Ω z → κ → ℤ} {k : α → ι → ℕ → κ → ℤ}
    (hd : Fintype.card κ = 2) (hv : V.PosDef) (hA : Powers A)
    (hh : Probe h H) (hn : Tendsto n f atTop)
    (hw : ∀ᶠ z in f, GaussianWalk (μ z) (n z) (Y z) m V K C)
    (hk : ∀ᶠ z in f, ∀ a, Follows A m (p a) R (k z a) (n z))

include hd hv hA hn hw hk in
theorem word_transition (b : Fin q → ι) (hx : x ∈ interior q) (hr : Regular A x) (i : Fin q) :
    Tendsto (fun z ↦ atomScale 2 (logGap (n z) (x i)) *
      stepChance (μ z) (Y z) (beforeAt x i (n z)) (whenAt x i (n z))
        (request (k z (b i)) (k z (previous b i)) x i (n z))) f
      (𝓝 (center V * gateAt (shapes V p) (overlap A p) b x i)) := by
  rw [← gate_eq]
  have hg := moving_gaussian hv hA hx hr.inj hn (hk.mono fun _ he ↦ he (b i))
    (hk.mono fun _ he ↦ he (previous b i)) (hr.no_tie hx _ _ (i := i))
  refine gaussian_transition (C := C) ((logGap_tendsto (mem_interior.mp hx i).1).comp hn) ?_ hg
  filter_upwards [hw,hn.eventually (log_inside hx)] with z hz ht
  obtain ⟨hl,hu,he⟩ := gap_endpoints ht i
  have ha := hz.local_limit hl hu (request (k z (b i)) (k z (previous b i)) x i (n z))
  rw [he,hd] at ha
  exact ha

include hd hv hA hh hn hw hk in
theorem scaledWord_limit (b : Fin q → ι) :
    ∀ᵐ x ∂volume, x ∈ interior q →
      Tendsto (fun z ↦ scaledWord (μ z) (Y z) (k z) (readout h (n z)) b (logGap (n z) ∘ x))
        f (𝓝 (center V ^ q * recordWeight (shapes V p) (overlap A p) h b x)) := by
  filter_upwards [regular_ae A q,hh.at_summit b] with x hr ht hx
  have he (i : Fin q) : Tendsto (fun z ↦ atomScale 2 (logGap (n z) (x i)) *
      stepWord (μ z) (Y z) (k z) (readout h (n z)) b (logGap (n z) ∘ x) i) f
      (𝓝 (center V * factor (shapes V p) (overlap A p) h b x i)) := by
    have hp := (ht hx i).tendsto.comp ((when_log hx hr.inj i).comp hn)
    rw [factor,mul_left_comm]
    refine (hp.mul (word_transition hd hv hA hn hw hk b hx hr i)).congr fun z ↦ ?_
    rw [mul_left_comm]
    rfl
  simpa only [scaledWord,recordWeight,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,Function.comp_apply] using tendsto_finsetProd univ fun i _ ↦ he i

variable [f.IsCountablyGenerated]

include hd hv hA hh hn hw hk in
theorem diagram_single (b : Fin q → ι) :
    Tendsto (fun z ↦ (∑ g ∈ simplex q (n z), ∏ i,
      stepWord (μ z) (Y z) (k z) (readout h (n z)) b g i) / duration 2 (n z)^q) f
      (𝓝 (center V ^ q * ∫ x in interior q, recordWeight (shapes V p) (overlap A p) h b x)) := by
  have he := (log_region q).weighted_limit
    (F := fun z ↦ scaledWord (μ z) (Y z) (k z) (readout h (n z)) b) hn
    (pow_nonneg (mul_nonneg hh.size (abs_nonneg K)) q)
    (hw.mono fun z hz _ hg ↦ scaledWord_bound hd hz (k z) hh b hg)
    _ (scaledWord_limit hd hv hA hh hn hw hk b)
  simp only [scaledWord_sum,integral_const_mul] at he
  exact he

variable [Fintype ι]

include hd hv hA hh hn hw hk in
theorem diagram_limit (q : ℕ) :
    Tendsto (fun z ↦ wordDiagram (μ z) (Y z) (k z) (readout h (n z)) q (n z) /
      duration 2 (n z)^q) f
      (𝓝 (center V ^ q * recordCoeff (shapes V p) (overlap A p) h q)) := by
  simp only [wordDiagram,recordCoeff,mul_sum,sum_div]
  exact tendsto_finsetSum univ fun b _ ↦ by simpa only [sum_div] using diagram_single hd hv hA hh hn hw hk b

end Occupation

end
end
end PolynomialVisits
