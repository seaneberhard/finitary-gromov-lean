/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AbelianEntropy
public import PowerGap.ProbeConjugacy

/-! Operator error for unitary words over the real numbers. Both translations are isometries. -/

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

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


def ud (U V : Rot E) := ‖op U-op V‖
def ce (U V : Rot E) := ud (U*V) (V*U)

theorem ud.symm (U V : Rot E) : ud U V = ud V U := norm_sub_rev _ _
theorem ud.nonneg (U V : Rot E) : 0 ≤ ud U V := norm_nonneg _
theorem ud.tri (U V W : Rot E) : ud U W ≤ ud U V + ud V W :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem ud.left (U V W : Rot E) : ud (U*V) (U*W) = ud V W := by
  simp only [ud,map_mul,← mul_sub,op_left]
theorem ud.right (U V W : Rot E) : ud (V*U) (W*U) = ud V W := by
  simp only [ud,map_mul,← sub_mul,op_right]
theorem ud.inv (U V : Rot E) : ud U⁻¹ V⁻¹ = ud U V := by
  rw [← ud.left V,← ud.right U]
  rw [mul_assoc,inv_mul_cancel,mul_one,mul_inv_cancel,one_mul,ud.symm V U]

theorem ce.op_eq (U V : Rot E) : ce U V = commError (op U) V := by
  simp only [ce,ud,map_mul,commError]

theorem ce.symm (U V : Rot E) : ce U V = ce V U := ud.symm _ _
theorem ce.nonneg (U V : Rot E) : 0 ≤ ce U V := ud.nonneg _ _
theorem ce.comm (U V : Rot E) : ud ⁅U,V⁆ 1 = ce U V := by
  rw [← ud.right (V*U),one_mul,show ⁅U,V⁆*(V*U) = U*V by rw [commutatorElement_def]; group]
  rfl

theorem ce.inv (U V : Rot E) : ce U⁻¹ V = ce U V := by
  rw [ce,← ud.left U,← ud.right U,ce]
  simp only [mul_inv_cancel_left,mul_assoc,inv_mul_cancel,mul_one,ud.symm (V*U) (U*V)]
theorem ce.inv_right (U V : Rot E) : ce U V⁻¹ = ce U V := by
  rw [ce.symm,ce.inv,ce.symm]

theorem ce.mul (U V W : Rot E) : ce (U*V) W ≤ ce U W + ce V W := by
  unfold ce
  refine (ud.tri _ (U*W*V) _).trans ?_
  rw [mul_assoc U V W,mul_assoc U W V,ud.left,← mul_assoc U W V,← mul_assoc W U V,
    ud.right,add_comm]

end Sketch
end BGT.Gap.Power.Rotations
