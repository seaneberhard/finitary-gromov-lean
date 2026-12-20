/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FieldOrthogonal
public import PowerGap.ScalarBasis

/-! An unnormalized average over the real, complex or quaternionic scalar directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

def enlarge (J A : E →L[ℝ] E) := A + J*A*adjoint J

theorem enlarge_comm (k : Imaginary K) (A : E →L[ℝ] E) :
    K*enlarge K A = enlarge K A*K := by
  unfold enlarge
  rw [mul_add,add_mul,← mul_assoc K (K*A),← mul_assoc K K,k.square,
    mul_assoc (K*A),k.gram,neg_mul,one_mul,neg_mul,k.skew,mul_neg,
    neg_neg,mul_one,add_comm]

theorem enlarge_keep (j : Imaginary J) (anti : K*J = -(J*K)) (comm : K*A = A*K) :
    K*enlarge J A = enlarge J A*K := by
  unfold enlarge
  rw [mul_add,add_mul,comm,j.skew,mul_neg,mul_neg,neg_mul]
  congr 2
  rw [← mul_assoc K (J*A),← mul_assoc K J,anti,neg_mul,mul_assoc J K A,
    comm,neg_mul,← mul_assoc J A,mul_assoc (J*A),anti,mul_neg,neg_neg]
  simp only [mul_assoc]

theorem enlarge_both (jk : ScalarList J K) (A : E →L[ℝ] E) :
    J*enlarge J (enlarge K A) = enlarge J (enlarge K A)*J ∧
    K*enlarge J (enlarge K A) = enlarge J (enlarge K A)*K := by
  rcases jk with ⟨rfl,rfl⟩|⟨j,rfl⟩|⟨j,k,a⟩
  · simp
  · exact ⟨enlarge_comm j _,by simp⟩
  exact ⟨enlarge_comm j _,enlarge_keep j a (enlarge_comm k _)⟩

theorem enlarge_move (h : J = 0 ∨ Imaginary J) (m : J*op V = op V*J)
    (f : commError A V ≤ ε) :
    commError (enlarge J A) V ≤ ε+ε := by
  refine commError_add f ?_
  have p := (norm_nonneg _).trans f
  rcases h with rfl|j
  · simpa [commError] using p
  have u : commError J V ≤ 0 := by rw [commError,m,sub_self,norm_zero]
  have v : commError (adjoint J) V ≤ 0 := by rw [commError,j.skew,neg_mul,mul_neg,m,sub_self,norm_zero]
  have w := commError_mul (commError_mul u f j.norm (le_refl _)) v (le_refl _) (show ‖adjoint J‖ ≤ 1 by rw [adjoint.norm_map]; exact j.norm)
  simpa using w

end Sketch
end BGT.Gap.Power.Rotations
