/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianMultiply
public import PowerGap.Commutators
public import PowerGap.Median

/-! Scalar control of the Gram form for a pair of nearly commuting orthogonal maps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}


theorem difference_gram_comm {W : Rot E} (h : commError (op U) W ≤ ε)
    (k : commError (op V) W ≤ ε) :
    commError (adjoint (op U-op V)*(op U-op V)) W ≤ 8*ε := by
  have v : ‖op U-op V‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [norm_op U,norm_op V])
  have c : commError (op U-op V) W ≤ ε+ε := by
    rw [sub_eq_add_neg]
    exact commError_add h ((commError_neg _ _).le.trans k)
  exact (commError_mul ((commError_adjoint _ _).le.trans c) c
    ((adjoint.norm_map _).le.trans v) v).trans (by linarith)

theorem scalar_gram_unit {θ : ℝ} (h : ‖adjoint A*A-θ • 1‖ ≤ δ) (u : ‖x‖ = 1) :
    |‖A x‖^2-θ| ≤ δ := by
  have e := (norm_inner_le_norm (𝕜 := ℝ) ((adjoint A*A-θ • 1) x) x).trans
    (mul_le_mul_of_nonneg_right ((le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg x))
  change ‖⟪adjoint A (A x)-θ • x,x⟫‖ ≤ δ*‖x‖*‖x‖ at e
  rwa [inner_sub_left,adjoint_inner_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,Real.norm_eq_abs,u,one_pow,mul_one,mul_one,mul_one] at e

theorem scalar_gram_diameter {θ : ℝ} (h : ‖adjoint A*A-θ • 1‖ ≤ δ)
    (u : ‖x‖ = 1) (p : 0 ≤ ρ) (fit : ‖A x‖^2+2*δ ≤ ρ^2) : ‖A‖ ≤ ρ := by
  refine opNorm_le_of_unit_norm p (fun y hy => le_of_sq_le_sq ?_ p)
  linarith only [(abs_le.mp (scalar_gram_unit h u)).1,
    (abs_le.mp (scalar_gram_unit h hy)).2,fit]

end Sketch
end BGT.Gap.Power.Rotations
