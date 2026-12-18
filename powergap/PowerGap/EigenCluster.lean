/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FrameExceptions
public import PowerGap.AngleFilter

/-! The residual bounds each good eigenvalue separately. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

omit [FiniteDimensional ℝ E] in
theorem eigen_cluster (g : Diagonal b Y z) (c : ℝ) (i : A) (e : i ∉ badVectors b X) :
    |z i-c| ≤ 2*‖(Y-c • (1:E →L[ℝ] E))*X‖ := by
  let T := (Y-c • (1:E →L[ℝ] E))*X
  have a : ⟪T (b i), b i⟫ = (z i-c)*⟪X (b i), b i⟫ := by
    change ⟪Y (X (b i)) - c • X (b i), b i⟫ = _
    have f : ⟪Y (X (b i)), b i⟫ = ⟪X (b i), Y (b i)⟫ := g.symm _ _
    rw [inner_sub_left,f,g.eval,real_inner_smul_right,real_inner_smul_left,sub_mul]
  have h := abs_real_inner_le_norm (T (b i)) (b i)
  have t := T.le_opNorm (b i)
  rw [a,abs_mul,b.orthonormal.norm_eq_one,mul_one] at h
  rw [b.orthonormal.norm_eq_one,mul_one] at t
  have r := mul_le_mul_of_nonneg_left ((good_axis e).trans (le_abs_self _)) (abs_nonneg (z i-c))
  change _ ≤ 2*‖T‖
  linarith only [h,t,r]

theorem cosine_cluster (q : ℕ) (p : FlatMean (V^q) J H ε u X)
    (i) (good : i ∉ badVectors (angleBasis V) X) :
    |turnCos q (angleValues V i) - u.re| ≤ 4/H := by
  have e : Diagonal (angleBasis V) (cosOp (V^q)) (fun j => turnCos q (angleValues V j)) :=
    ⟨cosOp_symm _,cosOp_eval (angle_diag V) q⟩
  exact (eigen_cluster e u.re i good).trans
    ((mul_le_mul_of_nonneg_left p.cosine (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem gram_cluster (g : Diagonal b (adjoint Y*Y) z)
    (i : A) (e : i ∉ badVectors b X) :
    z i ≤ 2*‖(adjoint Y*Y)*X‖ := by
  have h := eigen_cluster g 0 i e
  rw [sub_zero,zero_smul,sub_zero] at h
  exact (le_abs_self _).trans h

end Sketch
end BGT.Gap.Power.Rotations
