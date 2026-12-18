/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScalarMean

/-! The same averaging witness controls the singular values and the real spectrum. -/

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

structure FlatMean (V : Rot E) (J : E →L[ℝ] E) (H : ℕ) (ε : ℝ)
    (u : ℂ) (M : E →L[ℝ] E) : Prop where
  unit : ‖u‖ = 1
  close : ‖frame (M-1)‖ ≤ 27*ε
  residual : ‖(op V-scaleMatrix J u)*M‖ ≤ 2/H
  cosine : ‖(cosOp V-u.re • (1:E →L[ℝ] E))*M‖ ≤ 2/H

theorem FlatMean.gram (s : ScalarList J K) (p : FlatMean V J H ε u X) :
    ‖(adjoint (op V-scaleMatrix J u)*(op V-scaleMatrix J u))*X‖ ≤ 4/H := by
  rw [mul_assoc]
  have g : ‖adjoint (op V-scaleMatrix J u)‖ ≤ 2 := by
    rw [adjoint.norm_map]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_op _)
      ((scale_bound (scalar_cases s).1 _).trans_eq p.unit)).trans_eq (by norm_num))
  exact (norm_mul_le _ _).trans ((mul_le_mul g p.residual (norm_nonneg _) (by norm_num)).trans_eq
    (by ring))

theorem flat_mean [Nontrivial E] (s : ScalarList J K) (c : Commute J (op V))
    (f : FlatPowers J V (2*H) ε) (pos : 0 < H) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100) :
    ∃ (u : ℂ) (M : E →L[ℝ] E), FlatMean V J H ε u M := by
  obtain ⟨u,b,a,d⟩ := power_phase_approx s f pos nn tiny
  let M := twistAverage (adjoint (scaleMatrix J u)*op V) H
  have e := twist_residual (scale_unit s a b).2
    ((scale_bound (scalar_cases s).1 _).trans_eq b) V H
  refine ⟨u,M,b,?_,e,(cosine_residual s c a b M).trans e⟩
  refine twist_close _ pos _ ?_
  intro i hi
  rw [twist_frame s a b c]
  exact frame_scalar_approx s nn (f i (by omega)) (d i hi.le)

end Sketch
end BGT.Gap.Power.Rotations
