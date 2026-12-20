/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldReflection
public import PowerGap.SkewExpect

/-! Degree two comparison between any two orthogonal field lines outside the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 25000000

theorem ray_flip_inner (W : Rot E) (x z : E) :
    ⟪W z,x⟫ = ⟪W⁻¹ x,z⟫ := by
  change ⟪op W z,x⟫ = ⟪op W⁻¹ x,z⟫
  rw [← adjoint_inner_right (op W),adj_op_inv,real_inner_comm]

theorem ray_flip_test (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ ≤ 1)
    (fx : fieldLine J K x ≤ Qᗮ) (fy : fieldLine J K y ≤ Qᗮ)
    (orth : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ y,z⟫^2)| ≤
      (tower t 1164810)⁻¹ := by
  let V := negateOn (fieldLine J K (x-y))
  have v := field_sign s (field_sub fx fy)
  have flip : V⁻¹ x = y := by
    rw [show V⁻¹ = V from negateOn_inv _]
    exact field_swap s (nx.trans ny.symm) orth
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have d := h V v fit (fun _ => z) (fun _ => x) (fun _ => nz) (fun _ => nx.le)
  have q (U : Rot E) : ⟪(V*U) z,x⟫ = ⟪U⁻¹ y,z⟫ := by
    rw [ray_flip_inner,mul_inv_rev,show (U⁻¹ * V⁻¹) x = U⁻¹ (V⁻¹ x) from rfl,flip]
  have m (U : Rot E) : ⟪U z,x⟫ = ⟪U⁻¹ x,z⟫ := ray_flip_inner _ _ _
  unfold testProd at d
  simp only [prod_const,card_univ,Fintype.card_fin,q] at d
  simpa only [m] using d

theorem ray_square_sum {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E) (B : E →L[ℝ] E)
    (x : E) : ‖B x‖^2 = ∑ i, ⟪x,adjoint B (b i)⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner (B x) (B x)]
  exact sum_congr rfl fun i _ => by
    rw [adjoint_inner_right,sq,real_inner_comm (b i) (B x)]

theorem ray_compare (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nb : ‖B‖ ≤ 1)
    (fx : fieldLine J K x ≤ Qᗮ) (fy : fieldLine J K y ≤ Qᗮ)
    (orth : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    law.mean (fun U => ‖B (U⁻¹ x)‖^2) - law.mean (fun U => ‖B (U⁻¹ y)‖^2) ≤
      dR E * (tower t 1164810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    (ray_flip_test big h s nx ny (nz i) fx fy orth))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations
