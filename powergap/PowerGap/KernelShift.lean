/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayOperator
public import PowerGap.GramLine

/-! A degree two comparison for a fixed input and an arbitrary admissible rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

theorem shift_entry (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nz : ‖z‖ ≤ 1) (v : Admissible Q J K V) :
    |law.mean (fun U => ⟪U⁻¹ x,z⟫^2) - law.mean (fun U => ⟪U⁻¹ (V⁻¹ x),z⟫^2)| ≤
      (tower t 1164810)⁻¹ := by
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have d := h V v fit (fun _ => z) (fun _ => x) (fun _ => nz) (fun _ => nx)
  have q (U : Rot E) : ⟪(V*U) z,x⟫ = ⟪U⁻¹ (V⁻¹ x),z⟫ := by
    rw [ray_flip_inner,mul_inv_rev,show (U⁻¹ * V⁻¹) x = U⁻¹ (V⁻¹ x) from rfl]
  have m (U : Rot E) : ⟪U z,x⟫ = ⟪U⁻¹ x,z⟫ := ray_flip_inner _ _ _
  unfold testProd at d
  simp only [prod_const,card_univ,Fintype.card_fin,q] at d
  simpa only [m] using d

theorem shift_kernel (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1) (v : Admissible Q J K V) :
    law.mean (fun U => ‖B (U⁻¹ (V⁻¹ x))‖^2) - law.mean (fun U => ‖B (U⁻¹ x)‖^2) ≤
      dR E * (tower t 1164810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    ((abs_sub_comm _ _).le.trans (shift_entry big h nx (nz i) v)))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end Sketch
end BGT.Gap.Power.Rotations
