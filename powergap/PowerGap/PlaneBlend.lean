/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreContraction
public import PowerGap.SkewCut

/-! Averaging under conjugation preserves a family of left almost-identities on a contraction. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem blend_bound (p : ‖A‖ ≤ a) (q : ‖B‖ ≤ a) : ‖blend A B‖ ≤ a := by
  rw [blend,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A B,p,q]

variable [Nontrivial E]

theorem conjugate_blend (U : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (ex : δ < commError A U) :
    let X := blend (op U*A*op U⁻¹) A
    ‖X‖ ≤ ‖A‖ ∧ ‖vec (X-1)‖^2 ≤ ‖vec (A-1)‖^2 ∧
      ‖vec X‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have iso (M : E →L[ℝ] E) : ‖vec (op U*M*op U⁻¹)‖^2 = ‖vec M‖^2 := by
    rw [vec_scale,vec_scale,frame_right,frame_left]
  refine ⟨blend_bound (by rw [op_right,op_left]) le_rfl,?_,?_⟩
  · have z := iso (A-1)
    rw [mul_sub,mul_one,sub_mul,← map_mul,mul_inv_cancel,map_one] at z
    have y := blend_step (op U*A*op U⁻¹) A 1 (a := ‖vec (A-1)‖^2)
      (by rw [one_mul]; exact z.le) (by rw [one_mul])
    rwa [one_mul] at y
  rw [commError_as_conjugate,norm_sub_rev] at ex
  have h := pow_le_pow_left₀ pos (ex.le.trans (norm_lt_vec _)) 2
  linarith only [iso A,blend_energy (op U*A*op U⁻¹) A,h]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem blend_restrict (p : ‖B * op U * A‖ ≤ ε) (q : ‖B*A‖ ≤ ε) :
    ‖B * blend (op U*A*op U⁻¹) A‖ ≤ ε := by
  rw [blend,mul_smul_comm,mul_add,← mul_assoc B (op U*A),← mul_assoc B (op U)]
  exact blend_bound (by rw [op_right]; exact p) q

end Sketch
end BGT.Gap.Power.Rotations
