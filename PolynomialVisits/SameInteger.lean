module

public import PolynomialVisits.TranslatePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reindexing the common sample in the translated test -/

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

open Blocks
variable {a : Bool → ℤ}

def oneSample (E : Finset ℕ) := Fintype.piFinset (fun _ : Unit ↦ E)
def oneRead (x : ℝ) (z : Unit → ℕ) := origin x (z ())
def shiftFull (P : ℤ[X]) (a : Bool → ℤ) (W : ℕ → ℂ) :=
  full (atShift P a true) (full (atShift P a false) W)
def shiftPoint (i : Bool) : Σ _ : Unit, Bool := ⟨(),i⟩
def atLevel {α : Type*} (P : ℤ[X]) (a : Bool → ℤ) (x : ℝ)
    (U : ℤ[X] → ℝ → ℕ → ℕ → α) (i : Bool) (j : ℕ) :=
  U (atShift P a i) x j ∘ oneRead x

theorem single_mean (x : ℝ) (W : ℕ → ℂ) :
    sampleMean (oneSample (range (dyad x).card)) (W ∘ oneRead x) = complexMean (dyad x) W := by
  rw [←reindex,sampleMean,complexMean,oneSample,Fintype.card_piFinset]
  simp only [Fintype.prod_unique]
  congr 1
  refine sum_bij' (fun z _ ↦ z ()) (fun n _ _ ↦ n)
    (fun z hz ↦ Fintype.mem_piFinset.mp hz ()) (fun _ h ↦ Fintype.mem_piFinset.mpr fun _ ↦ h)
    ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  intro z _
  exact funext fun ⟨⟩ ↦ rfl

theorem single_bound (hW : ∀ a ∈ dyad x, ‖W a‖ ≤ 1) :
    ∀ z ∈ oneSample (range (dyad x).card), ‖(W ∘ oneRead x) z‖ ≤ 1 := fun _ hz ↦
  hW _ (in_interval (Fintype.mem_piFinset.mp hz ()))

theorem shift_pair (hn : ∀ i, ∀ n ∈ dyad x, (atShift P a i).eval (n:ℤ) ≠ 0) (W : ℕ → ℂ) :
    Paired (oneSample (range (dyad x).card)) (W ∘ oneRead x) (shiftFull P a W ∘ oneRead x)
      (atLevel P a x largeCount false) (atLevel P a x largeCount true)
      (atLevel P a x smallSign false) (atLevel P a x smallSign true) (indices x) := by
  intro j hj z hz
  have he : oneRead x z ∈ dyad x := in_interval (Fintype.mem_piFinset.mp hz ())
  simp only [Function.comp_apply,shiftFull,atLevel]
  rw [carries (hn true) _ j hj _ he,carries (hn false) _ j hj _ he]
  ring

theorem vector_shift (hx : 0 < x)
    (hb : ∀ i, ∀ n ∈ dyad x, (sizeValue (atShift P a i) n:ℝ) ≤ exp (log x * B))
    (j : ℕ) (z : Unit → ℕ) (hz : z ∈ oneSample (range (dyad x).card)) (i : Bool) :
    vectors (fun _ : Unit ↦ repeated P) (fun _ ↦ offsets a x) (log x) B j
      (fun _ _ ↦ true) z (shiftPoint i) =
      ((atLevel P a x largeCount i j z:ℕ):ℤ) := by
  have he : oneRead x z ∈ dyad x := in_interval (Fintype.mem_piFinset.mp hz ())
  change vector (repeated P) (offsets a x) (log x) B j (fun _ ↦ true) (z ()) i = _
  rw [vector_eq]
  simp only [atLevel,Function.comp_apply,largeCount,high_eq hx (hb i _ he)]
  simp [raw,asInt,Valuations.count,Valuations.order,shift_eval,sizeValue,oneRead]

theorem shifted_test (hP : Regular P) (ha : RelativelyPrime (repeated P) a) : ∃ R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
    CollisionTest (oneSample (range (dyad x).card)) (W ∘ oneRead x) (shiftFull P a W ∘ oneRead x)
      (atLevel P a x largeCount false) (atLevel P a x largeCount true)
      (atLevel P a x smallSign false) (atLevel P a x smallSign true)
      (indices x) (factorCount P) R := by
  obtain ⟨B,hB,h⟩ := shifted_setting hP ha
  have he : shiftPoint false ≠ shiftPoint true := by simp [shiftPoint]
  have hp : ∀ i, Family ((fun _ : Unit ↦ repeated P) i) := fun _ ↦ repeated_family hP
  obtain ⟨Q,R,T,hc⟩ := local_laws (subtract_onto he) (by simp : 0 < Fintype.card Unit)
    hp (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1/2) hB
  refine ⟨2*R,?_⟩
  filter_upwards [h,eventually_time T,tendsto_log_atTop.eventually hc,eventually_gt_atTop 0]
    with x hx ht hu h0
  intro W hW
  have hs : Samples (fun _ : Unit ↦ repeated P) (fun _ ↦ offsets a x) 0 (fun _ ↦ (dyad x).card)
      2 (1/2) B (log x) (lastTime x) := fun _ ↦ hx.1
  have hg : grid (indices x) ⌊log (log x)⌋₊ (lastTime x) 0 :=
    ⟨le_rfl,zero_le_one,by simpa using ht.2,Subset.rfl⟩
  have hd := hu hs ht.1 hg (fun _ _ ↦ true)
  have heq : cells (fun _ : Unit ↦ repeated P) (fun _ ↦ offsets a x) 0 (fun _ ↦ (dyad x).card)
      (log x) (lastTime x) = oneSample (range (dyad x).card) := by
    unfold cells oneSample
    ext z
    simp only [Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    change z i ∈ conditioned (repeated P) (offsets a x) (dyad x).card (frozen (log x) (lastTime x)) 0 ↔ _
    rw [hx.2.1]
  rw [heq] at hd
  refine hd.pair hp he rfl rfl (single_bound (full_bound _ (full_bound _ hW))) (single_bound hW)
    (shift_pair hx.2.2.2 W) (fun _ hj ↦ (mem_Icc.mp hj).1) ?_
  intro j _ z hz
  rw [vector_shift h0 hx.2.2.1 j z hz,vector_shift h0 hx.2.2.1 j z hz,Int.natCast_inj]

def sameShiftEvent (P : ℤ[X]) (a : Bool → ℤ) (x : ℝ) (W : ℕ → ℂ) (j : ℕ) (n : ℕ) :=
  if smallSign (atShift P a false) x j n = smallSign (atShift P a true) x j n ∧
      largeCount (atShift P a false) x j n = largeCount (atShift P a true) x j n then W n else 0

/-- Two coprime translates on the same integer. The weight W may in particular be
the product of the two squarefree indicators. -/
theorem shifted_collision (hP : Regular P) (ha : RelativelyPrime (repeated P) a) :
    ∃ R : ℝ, ∀ᶠ x : ℝ in atTop, ∀ W : ℕ → ℂ, (∀ n ∈ dyad x, ‖W n‖ ≤ 1) →
    ∑ j ∈ indices x, ‖(√(j:ℝ):ℂ)*complexMean (dyad x) (sameShiftEvent P a x W j) -
      (complexMean (dyad x) W + complexMean (dyad x) (shiftFull P a W)) /
        (4*(√(π*factorCount P):ℂ))‖^2 / (j:ℝ) ≤ R := by
  obtain ⟨R,hR⟩ := shifted_test hP ha
  refine ⟨R,?_⟩
  filter_upwards [hR] with x hx
  intro W hW
  have hh := hx W hW
  unfold CollisionTest at hh
  rw [single_mean,single_mean] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_)) hh
  rw [←single_mean x (sameShiftEvent P a x W j)]
  rfl

end Signs

end
end
end PolynomialVisits
