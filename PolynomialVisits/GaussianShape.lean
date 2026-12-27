module

public import PolynomialVisits.GaussianWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian weights and their decay for a diverging displacement -/

namespace PolynomialVisits
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Occupation
open Filter MeasureTheory Matrix
open scoped Topology
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ} {w : κ → ℝ}
    {f : Filter α} {Y : α → κ → ℝ} {b : α → ℝ}

def gaussianEnergy (V : Matrix κ κ ℝ) (w : κ → ℝ) := w ⬝ᵥ (V⁻¹ *ᵥ w) / 2

def rho (V : Matrix κ κ ℝ) (w : κ → ℝ) := exp (-gaussianEnergy V w)

theorem rho_pos (V : Matrix κ κ ℝ) (w : κ → ℝ) : 0 < rho V w := exp_pos _

theorem rho_le (hv : V.PosDef) (w : κ → ℝ) : rho V w ≤ 1 := by
  have he := hv.inv.posSemidef.dotProduct_mulVec_nonneg w
  rw [star_trivial] at he
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg he (by norm_num)))

@[simp] theorem rho_zero (V : Matrix κ κ ℝ) : rho V 0 = 1 := by simp [rho,gaussianEnergy]

theorem gaussValue_neg (V : Matrix κ κ ℝ) (w : κ → ℝ) :
    gaussValue V (-w) = center V * rho V w := by
  rw [gaussValue,center_eq,rho,gaussianEnergy,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,neg_div]
  ring

theorem gaussianEnergy_smul (V : Matrix κ κ ℝ) (w : κ → ℝ) (a : ℝ) :
    gaussianEnergy V (a • w) = a^2 * gaussianEnergy V w := by
  rw [gaussianEnergy,gaussianEnergy,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem gaussianEnergy_continuous (V : Matrix κ κ ℝ) : Continuous (gaussianEnergy V) := by
  have hh : Continuous fun x ↦ V⁻¹ *ᵥ x := continuous_const.matrix_mulVec continuous_id
  exact (continuous_id.dotProduct hh).div_const 2

/-- It suffices to find a vanishing scalar that takes the displacement
to a nonzero vector. No uniform comparison of norms is needed. -/
theorem gaussian_decay (hv : V.PosDef) (hb : Tendsto b f (𝓝 0)) (hw : w ≠ 0)
    (hy : Tendsto (fun z ↦ b z • Y z) f (𝓝 w)) :
    Tendsto (fun z ↦ gaussValue V (Y z)) f (𝓝 0) := by
  have hp : 0 < gaussianEnergy V w := by
    have hh := hv.inv.dotProduct_mulVec_pos hw
    rw [star_trivial] at hh
    exact div_pos hh (by norm_num)
  have he : Tendsto (fun z ↦ (b z)^2 * gaussianEnergy V (Y z)) f (𝓝 (gaussianEnergy V w)) :=
    ((gaussianEnergy_continuous V).continuousAt.tendsto.comp hy).congr fun z ↦ gaussianEnergy_smul ..
  have hh := he.eventually (lt_mem_nhds hp)
  have hl : Tendsto (fun z ↦ (b z)^2) f (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hb.pow 2,?_⟩
    filter_upwards [hh] with z hz
    exact lt_of_le_of_ne (sq_nonneg _) fun h ↦ by rw [← h,zero_mul] at hz; exact (lt_irrefl _ hz)
  have hg : Tendsto (fun z ↦ gaussianEnergy V (Y z)) f atTop := by
    refine (he.pos_mul_atTop hp hl.inv_tendsto_nhdsGT_zero).congr' ?_
    filter_upwards [hl.eventually self_mem_nhdsWithin] with z hz
    have hn : (b z)^2 ≠ 0 := (show 0 < (b z)^2 from hz).ne'
    rw [Pi.inv_apply,mul_comm ((b z)^2),mul_assoc,mul_inv_cancel₀ hn,mul_one]
  have hu := (tendsto_exp_atTop.comp hg).inv_tendsto_atTop.div_const
    ((√(2*π))^Fintype.card κ * √V.det)
  rw [zero_div] at hu
  exact hu.congr fun z ↦ by simp [gaussValue,gaussianEnergy,neg_div,exp_neg]

end Occupation

end
end
end PolynomialVisits
