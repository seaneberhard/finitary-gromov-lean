/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpreadEnergy

/-! A reflection kills the mixed term between the exceptional subspace and its orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)]
variable [FiniteDimensional ℝ E]

theorem mirror_test (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (flip : Admissible Q J K U) (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) :
    |law.mean (fun V => ⟪V⁻¹ x,y⟫^2) -
      law.mean (fun V => ⟪V⁻¹ (U⁻¹ x),y⟫^2)| ≤ (tower t 1164810)⁻¹ := by
  have fit : Fintype.card (Fin 2) ≤ momentOrder t (finrank ℝ E) := by
    rw [Fintype.card_fin]
    exact (by decide : 2 ≤ 6000001).trans (big.trans
      ((Nat.le_self_pow (by decide : 65 ≠ 0) _).trans (moment_order_base big _)))
  have a := h U flip fit (fun _ => y) (fun _ => x) (fun _ => ny) (fun _ => nx)
  have q (V : Rot E) : ⟪(U*V) y,x⟫ = ⟪V⁻¹ (U⁻¹ x),y⟫ := by
    rw [ray_flip_inner,mul_inv_rev];rfl
  have m (V : Rot E) : ⟪V y,x⟫ = ⟪V⁻¹ x,y⟫ := ray_flip_inner _ _ _
  unfold testProd at a
  simpa only [prod_const,card_univ,Fintype.card_fin,q,m] using a

theorem mirror_move (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (flip : Admissible Q J K U) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1) :
    beam law B x - beam law B (U⁻¹ x) ≤ dR E * (tower t 1164810)⁻¹ := by
  let b := stdOrthonormalBasis ℝ E
  unfold beam
  simp_rw [ray_square_sum b B]
  rw [expect_sum,expect_sum,← sum_sub_distrib]
  have nz (i) : ‖adjoint B (b i)‖ ≤ 1 := by
    refine ((adjoint B).le_opNorm _).trans ?_
    rw [adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one]
    exact nb
  refine (sum_le_sum (fun i _ => le_trans (le_abs_self _)
    (mirror_test big h flip nx (nz i)))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

theorem mirror_split [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (p : P = forbidden J K Q) (nx : ‖x‖ ≤ 1) (nb : ‖B‖ ≤ 1)
    (dust : dR E*(tower t 1164810)⁻¹ ≤ δ) :
    beam law B x ≤ beam law B (P.starProjection x) +
      ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ)+δ := by
  obtain ⟨U,hU,flip⟩ := kernel_flip s p x
  have mv := (mirror_move big h hU nx nb).trans dust
  have cut := starProjection_add_starProjection_orthogonal (K := P) x
  have eq : U⁻¹ x = P.starProjection x - Pᗮ.starProjection x := by
    rw [two_smul] at flip
    calc
      _ = x-(Pᗮ.starProjection x+Pᗮ.starProjection x) := by rw [← flip];abel
      _ = _ := by conv_lhs => lhs;rw [← cut]
                  abel
  have par (V : Rot E) : ‖B (V⁻¹ x)‖^2 + ‖B (V⁻¹ (U⁻¹ x))‖^2 =
      2*(‖B (V⁻¹ (P.starProjection x))‖^2 + ‖B (V⁻¹ (Pᗮ.starProjection x))‖^2) := by
    rw [eq,show V⁻¹ x = V⁻¹ (P.starProjection x) + V⁻¹ (Pᗮ.starProjection x) by
      rw [← map_add,cut],map_add,map_sub,map_sub,norm_add_sq_real,norm_sub_sq_real]
    ring
  have pair : beam law B x + beam law B (U⁻¹ x) =
      2*(beam law B (P.starProjection x)+beam law B (Pᗮ.starProjection x)) := by
    unfold beam
    rw [← Law.mean_add,← Law.mean_add,← expect_scale]
    simp_rw [par]
  have w : Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ := p ▸ Pᗮ.starProjection_apply_mem _
  have u : beam law B (Pᗮ.starProjection x) ≤ ‖Pᗮ.starProjection x‖^2*(2*‖frame B‖^2+δ) :=
    (ray_input big h s dim nb w).trans (mul_le_mul_of_nonneg_left (add_le_add_right dust _) (sq_nonneg _))
  have dp := (mul_nonneg (dR_nonneg _) (inv_pos.mpr (tower_pos _ _)).le).trans dust
  linarith only [pair,mv,u,dp]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
