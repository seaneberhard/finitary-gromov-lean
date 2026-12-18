/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ClearCorner
public import PowerGap.RotationDistance

/-! Transfer the entry bounds to normalized tensor differences and remove the tested coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

theorem OnPairs.tensor_diff (p : 0 ≤ r) (h : OnPairs J K Q (op U - op V) (r*‖op U-op V‖)) :
    OnPairs J K Q (mat (point U - point V)) (r*‖point U-point V‖) := by
  rw [point,point,← frame_sub]
  intro x y z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mat_op _) p)
  rw [frame,map_smul,mat_vec,smul_apply,real_inner_smul_left,abs_mul,norm_smul,
    Real.norm_eq_abs,← mul_assoc,mul_comm r,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y z) (abs_nonneg _)

variable [Nontrivial E]

theorem line_read (a : ScalarList J K) (p : 0 ≤ r) (q : 0 ≤ s)
    (h : OnPairs J K Q (mat X) (r*‖X‖))
    (inside : lineTest J K (forbidden J K Q) ≤ T) (small : ‖T.starProjection X‖ ≤ s+s) :
    ‖tensorBoth (forbidden J K Q)ᗮ.starProjection (Tᗮ.starProjection X)‖ ≤
      dR E^2*(r*‖X‖+(s+s)) := by
  have e : ‖mat (Tᗮ.starProjection X)-mat X‖ ≤ s+s := by
    rw [starProjection_orthogonal_val,map_sub,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (mat_op _).trans small
  exact corner_thin a (by positivity) (h.perturb e)
    (orthogonal_le inside (Tᗮ.starProjection_apply_mem X))

theorem read_balance {d x : ℝ} (v : 1 ≤ d) (p : 0 ≤ s) (np : 0 ≤ x)
    (l : 8*d^2*r ≤ 1) (f : 64*d^2*s ≤ δ) (m : 8*ε ≤ δ)
    (y : x ≤ s+s+(x/2+(2*ε+4*s)+d^2*(r*x+(s+s)))) : x ≤ δ := by
  have a : 1 ≤ d^2 := one_le_pow₀ v
  have b : s ≤ d^2*s := le_mul_of_one_le_left p a
  linarith only [y,b,f,m,mul_le_mul_of_nonneg_right l np]

end Sketch
end BGT.Gap.Power.Rotations
