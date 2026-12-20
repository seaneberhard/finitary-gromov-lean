/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelFlip
public import PowerGap.KernelLoss

/-! A map small on the translated range of a common contraction is small on every good direction. -/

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

variable [Nontrivial E]

theorem kernel_action (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 1164810)⁻¹ ≤ 1/32)
    (unit : ‖x‖ ≤ 1) (hit : ∀ i ∈ law.atoms, ‖adjoint A (i.2⁻¹ x)‖ ≤ δ) :
    ‖Pᗮ.starProjection x‖^2 ≤ 4*(δ^2 + dR E*(tower t 1164810)⁻¹) := by
  have g : ‖adjoint A‖ ≤ 1 := (adjoint.norm_map _).le.trans f
  have a : ‖frame (adjoint A-1)‖^2 ≤ 1/32 := by
    rw [← adjoint_one (𝕜 := ℝ) (E := E),← map_sub,ray_frame_adjoint]
    exact cost
  obtain ⟨V,v,q⟩ := kernel_flip s p x
  have d := kernel_loss big h s dim g a fee
    (show Pᗮ.starProjection x ∈ (forbidden J K Q)ᗮ by rw [← p];exact Pᗮ.starProjection_apply_mem _)
  have u : law.mean (fun U => ‖adjoint A (U⁻¹ x)‖^2) ≤ δ^2 := by
    refine le_trans ?_ (law.mean_const _).le
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hit i hi) 2) (law.pos _ hi)
  have w := shift_kernel big h unit g v
  have z := kernel_diff law (adjoint A) q
  linarith only [d,u,w,z,mul_nonneg (dR_nonneg E) (inv_nonneg.mpr (tower_pos t 1164810).le)]

theorem kernel_restrict (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (s : ScalarList J K) (p : P = forbidden J K Q)
    (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (f : ‖A‖ ≤ 1) (cost : ‖frame (A-1)‖^2 ≤ 1/32)
    (fee : dR E*(tower t 1164810)⁻¹ ≤ 1/32)
    (u : ‖M‖ ≤ 2) (hit : ∀ i ∈ law.atoms, ‖M*op i.2*A‖ ≤ δ)
    (c : 0 ≤ ε) (r : 16*(δ^2 + dR E*(tower t 1164810)⁻¹) ≤ ε^2) :
    ‖M*Pᗮ.starProjection‖ ≤ ε := by
  rw [← adjoint.norm_map (M*Pᗮ.starProjection),transpose_mul,proj_adj]
  refine opNorm_le_of_unit_norm c (fun x nx => ?_)
  let y := (1/2:ℝ) • x
  have ny : ‖y‖ = 1/2 := by rw [show y=(1/2:ℝ) • x from rfl,norm_smul,nx,mul_one,
    Real.norm_of_nonneg (by norm_num)]
  have a : ‖adjoint M y‖ ≤ 1 := by
    refine ((adjoint M).le_opNorm _).trans ?_
    rw [adjoint.norm_map,ny]
    linarith only [u]
  have v (i) (hi : i ∈ law.atoms) : ‖adjoint A (i.2⁻¹ (adjoint M y))‖ ≤ δ := by
    have d := (adjoint (M*op i.2*A)).le_opNorm y
    rw [adjoint.norm_map,transpose_mul,transpose_mul,adj_op_inv] at d
    exact d.trans ((mul_le_of_le_one_right (norm_nonneg _) (by rw [ny];norm_num)).trans (hit i hi))
  have w := kernel_action big h s p dim f cost fee a v
  unfold y at w
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow] at w
  apply le_of_sq_le_sq _ c
  change ‖Pᗮ.starProjection (adjoint M x)‖^2 ≤ _
  linarith only [w,r]

end Sketch
end BGT.Gap.Power.Rotations
