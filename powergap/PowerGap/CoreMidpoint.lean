/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoreTrace

/-! A descent by midpoints, keeping the distance to the identity bounded after arbitrary continuations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}


def blend (A B : E →L[ℝ] E) := ((1:ℝ)/2) • (A+B)

theorem blend_energy (A B : E →L[ℝ] E) :
    ‖vec (blend A B)‖^2 + ‖vec (A-B)‖^2/4 = (‖vec A‖^2+‖vec B‖^2)/2 := by
  rw [blend,vec_smul,vec_add,vec_sub,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem blend_step (A B M : E →L[ℝ] E)
    (x : ‖vec (M*A-1)‖^2 ≤ a) (y : ‖vec (M*B-1)‖^2 ≤ a) :
    ‖vec (M*blend A B-1)‖^2 ≤ a := by
  have e : M*blend A B-1 = blend (M*A-1) (M*B-1) := by
    rw [blend,blend,mul_smul_comm,mul_add]
    module
  rw [e]
  linarith only [blend_energy (M*A-1) (M*B-1),x,y,sq_nonneg ‖vec ((M*A-1)-(M*B-1))‖]

theorem blend_save [Nontrivial E] (V : Rot E) (A : E →L[ℝ] E)
    (pos : 0 ≤ δ) (notFixed : δ < ‖vec (op V*A-A)‖) :
    ‖vec (blend (op V*A) A)‖^2 + δ^2/4 ≤ ‖vec A‖^2 := by
  have h : ‖vec (op V*A)‖^2 = ‖vec A‖^2 := by rw [vec_scale,vec_scale,frame_left]
  linarith only [h,blend_energy (op V*A) A,pow_le_pow_left₀ pos notFixed.le 2]

theorem norm_lt_vec (A : E →L[ℝ] E) : ‖A‖ ≤ ‖vec A‖ := by
  have g := mat.le_opNorm (vec A)
  rw [mat_vec] at g
  exact g.trans (mul_le_of_le_one_left (norm_nonneg _) mat_bound)

end Sketch
end BGT.Gap.Power.Rotations
