module

public import PolynomialVisits.CopyMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two-copy test on a pair of independent dyadic samples -/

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
def copyPoint (i : Bool) : Σ _ : Bool, Unit := ⟨i,()⟩
def copyPolys (P : ℤ[X]) (_ : Bool) := singlePoly P
def copies (x : ℝ) (W : ℕ → ℂ) := atPair x (fun n m ↦ W n * W m)
def reader {α : Type*} (x : ℝ) (U : ℕ → ℕ → α) (i : Bool) (j : ℕ) (z : Bool → ℕ) :=
  U j (origin x (z i))

theorem copies_le (hW : ∀ a ∈ dyad x, ‖W a‖ ≤ 1) :
    ∀ z ∈ pairs (range (dyad x).card), ‖copies x W z‖ ≤ 1 := by
  intro z hz
  have he (i) := hW _ (in_interval (Fintype.mem_piFinset.mp hz i))
  rw [copies,atPair,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (he false)).trans (he true)

theorem copies_paired (h : Carries (dyad x) Z W f σ S) :
    Paired (pairs (range (dyad x).card)) (copies x W) (copies x f)
      (reader x Z false) (reader x Z true) (reader x σ false) (reader x σ true) S := by
  intro j hj z hz
  have he (i) := h j hj _ (in_interval (Fintype.mem_piFinset.mp hz i))
  simp only [copies,atPair,reader]
  rw [he false,he true];ring

theorem vector_copy (hx : 0 < x)
    (hb : ∀ n ∈ dyad x, (sizeValue P n:ℝ) ≤ exp (log x * B))
    (j : ℕ) (z : Bool → ℕ) (hz : z ∈ pairs (range (dyad x).card)) (i : Bool) :
    vectors (copyPolys P) (fun _ ↦ shiftsAt x) (log x) B j (fun _ _ ↦ true) z (copyPoint i) =
      ((reader x (largeCount P x) i j z:ℕ):ℤ) := by
  change vector (singlePoly P) (shiftsAt x) (log x) B j (fun _ ↦ true) (z i) () = _
  rw [vector_eq]
  exact congrArg Nat.cast (translated_count hx hb j (Fintype.mem_piFinset.mp hz i))

theorem copy_test (hP : Regular P) : ∃ R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
    CollisionTest (pairs (range (dyad x).card)) (copies x W) (copies x (full P W))
      (reader x (largeCount P x) false) (reader x (largeCount P x) true)
      (reader x (smallSign P x) false) (reader x (smallSign P x) true)
      (indices x) (factorCount P) R := by
  obtain ⟨B,hB,h⟩ := eventual_setting hP.ne
  have he : copyPoint false ≠ copyPoint true := by simp [copyPoint]
  have hp : ∀ i, Family (copyPolys P i) := fun _ ↦ hP.family
  obtain ⟨Q,R,T,hc⟩ := local_laws (subtract_onto he) (by simp : 0 < Fintype.card Unit)
    hp (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1/2) hB
  refine ⟨2*R,?_⟩
  filter_upwards [h,eventually_time T,tendsto_log_atTop.eventually hc,eventually_gt_atTop 0]
    with x hx ht hu h0
  intro W hW
  have hs : Samples (copyPolys P) (fun _ ↦ shiftsAt x) 0 (fun _ ↦ (dyad x).card)
      2 (1/2) B (log x) (lastTime x) := fun _ ↦ hx.1
  have hg : grid (indices x) ⌊log (log x)⌋₊ (lastTime x) 0 :=
    ⟨le_rfl,zero_le_one,by simpa using ht.2,Subset.rfl⟩
  have hd := hu hs ht.1 hg (fun _ _ ↦ true)
  have heq : cells (copyPolys P) (fun _ ↦ shiftsAt x) 0 (fun _ ↦ (dyad x).card)
      (log x) (lastTime x) = pairs (range (dyad x).card) := by
    unfold cells pairs
    ext z
    simp only [Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    change z i ∈ conditioned (singlePoly P) (shiftsAt x) (dyad x).card (frozen (log x) (lastTime x)) 0 ↔ _
    rw [hx.2.1]
  rw [heq] at hd
  refine hd.pair hp he rfl rfl (copies_le (full_bound P hW)) (copies_le hW)
    (copies_paired (carries hx.2.2.2 W)) (fun _ hj ↦ (mem_Icc.mp hj).1) ?_
  intro j _ z hz
  rw [vector_copy h0 hx.2.2.1 j z hz,vector_copy h0 hx.2.2.1 j z hz,Int.natCast_inj]

def matchedSigns (P : ℤ[X]) (x : ℝ) (W : ℕ → ℂ) (j : ℕ) :=
  (√(j:ℝ):ℂ) * twinMean (dyad x) (fun n m ↦
    if smallSign P x j n = smallSign P x j m ∧ largeCount P x j n = largeCount P x j m
      then W n * W m else 0)

/-- (collision) with the second power in the complex field, allowing either
of the real weights in the article. The two integers are independent. -/
theorem independent_collision (hP : Regular P) : ∃ R : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ W : ℕ → ℂ, (∀ a ∈ dyad x, ‖W a‖ ≤ 1) →
    ∑ j ∈ indices x, ‖matchedSigns P x W j -
      (complexMean (dyad x) W ^ 2 + complexMean (dyad x) (full P W)^2) /
      (4*(√(π*factorCount P):ℂ))‖^2 / (j:ℝ) ≤ R := by
  obtain ⟨R,hR⟩ := copy_test hP
  refine ⟨R,?_⟩
  filter_upwards [hR] with x hx
  intro W hW
  have hh := hx W hW
  unfold CollisionTest at hh
  have hm (W : ℕ → ℂ) :
      sampleMean (pairs (range (dyad x).card)) (copies x W) = complexMean (dyad x) W^2 :=
    twin_product x W
  rw [hm,hm] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_)) hh
  rw [matchedSigns,←twin_reindex]
  rfl

end Signs

end
end
end PolynomialVisits
