module

public import PolynomialVisits.CurveShift
public import PolynomialVisits.GaussianShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled increments of targets with uniformly bounded rounding errors -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory
open scoped Topology
variable {q T : ℕ} {x : Fin q → ℝ} {i j : Fin q} {u v : ℝ}
variable {κ : Type*} {A : Finset ℝ} {a : ℝ} {p r s : ℝ → κ → ℝ}
variable [Fintype κ] {m : κ → ℝ} {R : ℝ} {k k' : ℕ → κ → ℤ}
    {α : Type*} {f : Filter α} {n : α → ℕ} {l l' : α → ℕ → κ → ℤ}

/-- The allowed bounded error need not be constant as the sample changes. -/
def Follows (A : Finset ℝ) (m : κ → ℝ) (p : ℝ → κ → ℝ) (R : ℝ)
    (k : ℕ → κ → ℤ) (T : ℕ) :=
  ∀ j ∈ Icc 1 T, ‖(j:ℝ) • m + curve A p j - toRealVec (k j)‖ ≤ R

def residual (A : Finset ℝ) (m : κ → ℝ) (p : ℝ → κ → ℝ) (k : ℕ → κ → ℤ) (j : ℕ) :=
  (j:ℝ) • m + curve A p j - toRealVec (startAt k j)

theorem Follows.bound (h : Follows A m p R k T) (hA : Powers A) {j : ℕ} (hj : j ≤ T) :
    ‖residual A m p k j‖ ≤ |R| := by
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · have he : toRealVec (0 : κ → ℤ) = 0 := by ext; simp [toRealVec]
    simp [residual,hA.curve_zero,startAt,he]
  · rw [residual,startAt_pos _ hp]
    exact (h j (mem_Icc.mpr ⟨hp,hj⟩)).trans (le_abs_self _)

def rounding (A : Finset ℝ) (m : κ → ℝ) (p r : ℝ → κ → ℝ)
    (k k' : ℕ → κ → ℤ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  (√(logGap T (x i):ℝ))⁻¹ • (residual A m p k (whenAt x i T) -
    residual A m r k' (beforeAt x i T))

theorem rounding_small (hA : Powers A) (hx : x ∈ interior q) (i : Fin q)
    (hn : Tendsto n f atTop) (hk : ∀ᶠ z in f, Follows A m p R (l z) (n z))
    (hk' : ∀ᶠ z in f, Follows A m r R (l' z) (n z)) :
    Tendsto (fun z ↦ rounding A m p r (l z) (l' z) x i (n z)) f (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    ((logGap_tendsto (mem_interior.mp hx i).1).comp hn))
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (|R| + |R|))
  filter_upwards [hk,hk',hn.eventually (log_inside hx)] with z hz hz' hg
  obtain ⟨h₁,h₂,_⟩ := gap_endpoints hg i
  simp only [rounding,Function.comp_apply,norm_smul,norm_inv,Real.norm_of_nonneg (sqrt_nonneg _),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (hz.bound hA h₂) (hz'.bound hA (h₁.le.trans h₂)))) (by positivity)

def request (k k' : ℕ → κ → ℤ) (x : Fin q → ℝ) (i : Fin q) (T : ℕ) :=
  k (whenAt x i T) - startAt k' (beforeAt x i T)

omit [Fintype κ] in
theorem scaled_request (A : Finset ℝ) (m : κ → ℝ) (p r : ℝ → κ → ℝ)
    (k k' : ℕ → κ → ℤ) (hg : logGap T ∘ x ∈ simplex q T) (i : Fin q) :
    scaled m (logGap T (x i)) (request k k' x i T) =
      rounding A m p r k k' x i T - (along A p x i T + cross A p r x i T) := by
  have ht := gap_endpoints hg i
  have hp : 0 < whenAt x i T := (Nat.zero_le _).trans_lt ht.1
  have he : toRealVec (request k k' x i T) =
      toRealVec (k (whenAt x i T)) - toRealVec (startAt k' (beforeAt x i T)) := by
    ext; simp [toRealVec,request]
  rw [scaled,he,rounding,along,cross,residual,residual,startAt_pos _ hp,← smul_add,← smul_sub]
  congr 1
  rw [when_eq,Nat.cast_add,add_smul]
  abel

end Occupation

end
end
end PolynomialVisits
