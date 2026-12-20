/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WordTest

/-! The derivative of U Z U* along a left rotation is the commutator with its generator. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m n : ℕ} {C D : ℝ} {f g : Rot E → E →L[ℝ] E}

variable {t : ℕ} {V : Rot E} {u v : Rot E → ℝ} {F G : Rot E → E →L[ℝ] E}
set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E] {Q : Submodule ℝ E}
  {J K H X Y Z B : E →L[ℝ] E} {k : ℕ} {law : Law E}

def spun (Z : E →L[ℝ] E) (U : Rot E) := op U * Z * adjoint (op U)

omit [FiniteDimensional ℝ E] in
theorem mul_small (a : ‖X‖ ≤ 1) (b : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

theorem spun_small (a : ‖Z‖ ≤ 1) (U : Rot E) : ‖spun Z U‖ ≤ 1 :=
  mul_small (mul_small (norm_op _) a) ((adjoint.norm_map _).le.trans (norm_op _))

theorem MatrixWord.adj (p : MatrixWord V t m f F) :
    MatrixWord V t m (fun U => adjoint (f U)) (fun U => adjoint (F U)) := by
  refine ⟨p.test.adj,fun U => (adjoint.norm_map _).le.trans (p.jet.val U),
    fun U => (adjoint.norm_map _).le.trans (p.jet.der U),?_⟩
  intro U
  have j := p.jet.rem U
  rw [← adjoint.norm_map (f (V*U)-f U-stride t • F U),map_sub,map_sub,map_smulₛₗ] at j
  simpa using j

theorem Tangent.matrix (h : Tangent Q J K H) (t : ℕ) :
    MatrixWord (h.cayley (stride t)) t 1 op (fun U => H*op U) := by
  refine ⟨test_op.weaken le_rfl (wordBudget_one _ _),
    fun U => (norm_op U).trans (wordBudget_one _ _),
    fun U => (mul_small h.bound (norm_op U)).trans (wordBudget_one _ _),?_⟩
  intro U
  rw [map_mul]
  have e : op (h.cayley (stride t))*op U - op U - stride t • (H*op U) =
      (op (h.cayley (stride t))-1-stride t • H)*op U := by
    rw [sub_mul,sub_mul,one_mul,smul_mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul (h.remainder _) ((norm_op _).trans
    (wordBudget_one _ _)) (norm_nonneg _) (sq_nonneg _))

theorem spun_deriv (h : Tangent Q J K H) (U : Rot E) :
    (H*op U*Z+op U*0)*adjoint (op U) + op U*Z*adjoint (H*op U) =
      H*spun Z U - spun Z U*H := by
  rw [transpose_mul,h.skew,mul_neg,mul_neg,mul_zero,add_zero,spun,sub_eq_add_neg]
  simp only [mul_assoc]

theorem Tangent.spun (h : Tangent Q J K H) (big : 6000001 ≤ t)
    (dim : finrank ℝ E ≤ t^3000001) (z : ‖Z‖ ≤ 1) :
    MatrixWord (h.cayley (stride t)) t 4 (Sketch.spun Z)
      (fun U => H*Sketch.spun Z U - Sketch.spun Z U*H) := by
  have c := (((h.matrix t).mul (MatrixWord.fixed z) big dim).mul (h.matrix t).adj big dim)
  simp_rw [spun_deriv h] at c
  exact c

end Sketch
end BGT.Gap.Power.Rotations
