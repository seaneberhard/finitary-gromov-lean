/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PositiveSum

/-! A norm bound on a sum of positive operators controls the squared norm of its action. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} {S : I → Finset J}

omit [FiniteDimensional ℝ E] in
theorem PosFamily.sum_energy (p : PosFamily A θ) (cp : 0 < c)
    (fit : ‖∑ i, A i‖ ≤ c) (x : E) :
    ‖(∑ i, A i) x‖^2 ≤ c*⟪(∑ i, A i) x,x⟫ := by
  let T := ∑ i, A i
  have pos (z : E) : 0 ≤ ⟪T z,z⟫ := by
    simp only [T,sum_apply,sum_inner]
    exact sum_nonneg fun i _ => (p i).2.1 z
  have upper (z : E) : ⟪T z,z⟫ ≤ c*‖z‖^2 := by
    rw [sq,← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((T.le_opNorm z).trans (mul_le_mul_of_nonneg_right fit (norm_nonneg _))) (norm_nonneg _))
  have sym : ⟪T (T x),x⟫ = ⟪T x,T x⟫ := p.symm (T x) x
  have u := pos (c • x - T x)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    sym,real_inner_self_eq_norm_sq] at u
  change ‖T x‖^2 ≤ c*⟪T x,x⟫
  exact le_of_mul_le_mul_left (by linarith only [u,upper (T x)]) cp

end Sketch
end BGT.Gap.Power.Rotations
