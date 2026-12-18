/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedRange

/-! Approximate a family of unit vectors in a common space of smaller rank, and estimate the change of inner products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap Submodule
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x y z w : F} {ε : ℝ}

theorem unit_in_space {Q : Submodule ℝ F} (u : ‖x‖ = 1)
    (close : ‖x-y‖ ≤ ε) (tiny : ε < 1) (hy : y ∈ Q) :
    ∃ v : Q, ‖v‖ = 1 ∧ ‖x-(v:F)‖ ≤ 2*ε := by
  have yp : 0 < ‖y‖ := by
    have a := norm_sub_norm_le x y
    linarith only [a,close,tiny,u]
  let v := ‖y‖⁻¹ • y
  have v1 : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr yp),
      inv_mul_cancel₀ yp.ne']
  refine ⟨⟨v,Q.smul_mem _ hy⟩,v1,?_⟩
  have err : ‖y-v‖ ≤ ε := by
    have yv : ‖y‖ • v = y := smul_inv_smul₀ yp.ne' y
    have e : y-v = (‖y‖-1) • v := by rw [sub_smul,one_smul,yv]
    rw [e,norm_smul,Real.norm_eq_abs,v1,mul_one,← u]
    exact (abs_norm_sub_norm_le y x).trans ((norm_sub_rev _ _).le.trans close)
  change ‖x-v‖ ≤ 2*ε
  exact (norm_sub_le_norm_sub_add_norm_sub x y v).trans
    ((add_le_add close err).trans_eq (two_mul _).symm)

theorem inner_nearby (xx : ‖x‖ = 1) (ww : ‖w‖ = 1)
    (a : ‖x-z‖ ≤ ε) (b : ‖y-w‖ ≤ ε) :
    |⟪z,w⟫| ≤ |⟪x,y⟫|+2*ε := by
  have u := abs_real_inner_le_norm (x-z) w
  rw [inner_sub_left,ww,mul_one] at u
  have v := abs_real_inner_le_norm x (y-w)
  rw [inner_sub_right,xx,one_mul] at v
  rw [abs_le] at u v
  apply abs_le.mpr
  constructor <;> linarith only [a,b,u.1,u.2,v.1,v.2,le_abs_self ⟪x,y⟫,neg_le_abs ⟪x,y⟫]

end Sketch
end BGT.Gap.Power.Rotations
