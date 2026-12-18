/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RawAction

/-! Write the lifted covariance as a direct sum of copies of the covariance of a flattening. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

def tile (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F) (v : X → E) (y : V) :=
  pack b (fun a => v (e.symm (a,y)))

theorem reframe_pair (e : X ≃ U × V) (b : OrthonormalBasis U ℝ F) (f g : Rows X E) :
    ⟪f,g⟫ = ∑ y, ⟪tile e b f.ofLp y,tile e b g.ofLp y⟫ := by
  simp only [PiLp.inner_apply,tile,pack_inner]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem reframe_action (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f : Rows (I → D) E) (y : V) :
    tile e b (block v s f).ofLp y =
      mat (raw (tile e b v)) (tile e b f.ofLp y) := by
  rw [raw_at]
  simp only [tile,pack_inner]
  unfold pack
  simp only [block_row h,sum_tmul,smul_tmul',smul_sum,Finset.sum_smul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem block_form (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f g : Rows (I → D) E) :
    ⟪block v s f,g⟫ = ∑ y,
      ⟪mat (raw (tile e b v)) (tile e b f.ofLp y),tile e b g.ofLp y⟫ := by
  rw [reframe_pair e b]
  simp only [reframe_action h b]

theorem block_symm (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) : (block v s).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪block v s f,g⟫ = ⟪f,block v s g⟫
  rw [block_form h b v f g,reframe_pair e b f (block v s g)]
  simp only [reframe_action h b]
  exact sum_congr rfl fun _ _ => raw_symm _ _ _

theorem block_positive (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (v : (I → D) → E) (f : Rows (I → D) E) : 0 ≤ ⟪block v s f,f⟫ := by
  rw [block_form h b]
  simp only [raw_energy]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem block_square (h : Cooperates s e) (b : OrthonormalBasis U ℝ F)
    (bound : ‖mat (raw (tile e b v))‖ ≤ θ) (f : Rows (I → D) E) :
    ‖block v s f‖^2 ≤ θ*⟪block v s f,f⟫ := by
  rw [← real_inner_self_eq_norm_sq,reframe_pair e b,block_form h b,mul_sum]
  simp only [reframe_action h b]
  refine sum_le_sum fun y _ => ?_
  exact (real_inner_self_eq_norm_sq _).le.trans (raw_square _ (tile e b f.ofLp y) bound)

end Sketch
end BGT.Gap.Power.Rotations
