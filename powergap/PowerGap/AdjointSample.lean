/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TestMotion

/-! Test the sampled covariance on the unrecorded component of the adjoint displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct Submodule ContinuousLinearMap
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {t k : ℕ} {big : 6000001 ≤ t} {T Q W : Submodule ℝ F} {N M : F ⊗[ℝ] F}
  {ε : ℝ} {f : F → F} {V U : Rot F} {x y z g : F}

variable {Y : Finset (Rot F)} {D : F →L[ℝ] F}

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (b : OrthonormalBasis I ℝ X)
  {P : F ⊗[ℝ] X}

theorem recorded_adjoint (r : ‖D*W.starProjection‖ ≤ ε) (a : ‖z‖ = 1) :
    ‖W.starProjection (adjoint D z)‖ ≤ ε := by
  have p := le_opNorm (adjoint (D*W.starProjection)) z
  rw [adjoint.norm_map,a,mul_one,transpose_mul,proj_adj] at p
  exact p.trans r

theorem residual_pairing (big : 6000001 ≤ t) (a : ‖z‖ = 1)
    (r : ‖D*W.starProjection‖ ≤ invPower t 2000000)
    (m : ‖D y‖ ≤ invPower t 789998) (u : ‖y‖ ≤ 1) :
    ⟪dyad y,dyad (Wᗮ.starProjection (adjoint D z))⟫ ≤ (invPower t 789997)^2 := by
  rw [dyad_inner,starProjection_orthogonal_val,inner_sub_right,adjoint_inner_right]
  refine sq_le_sq.mpr (le_trans (abs_sub _ _) ?_)
  rw [abs_of_nonneg (invPower_pos big _).le]
  have e := abs_real_inner_le_norm (D y) z
  rw [a,mul_one] at e
  have h := (abs_real_inner_le_norm y (W.starProjection (adjoint D z))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) u).trans (recorded_adjoint r a))
  linarith only [e.trans m,h,invPower_mono big (by decide : 789998 ≤ 2000000),
    invPower_gain big (by decide : 789997 < 789998) (by norm_num : (2:ℝ) ≤ 6000001)]

theorem SmoothField.record_test (h : SmoothField big k Y f) (v : k*t^280668 < t^300000)
    (p : ‖P‖ ≤ power t 300000) (q : LinearMap.range (mat P).toLinearMap ≤ W)
    (u : V ∈ Y) (r : ‖(op V-1)*W.starProjection‖ ≤ invPower t 2000000)
    (a : ‖z‖ = 1) :
    ⟪signedSample b (outerField f) P,dyad (Wᗮ.starProjection (adjoint (op V-1) z))⟫
      ≤ (invPower t 789997)^2 := by
  have g (w : F) (m : w ∈ W) (l : ‖w‖ ≤ power t 300000) :=
    residual_pairing big a r (h.on_record v u r m l) (h.bound w)
  rw [signedSample,finiteAvg_inner]
  refine expect_le univ_nonempty fun i _ => ?_
  let w := mat P (signDirection b i)
  have m : w ∈ W := q ⟨signDirection b i,rfl⟩
  have l : ‖w‖ ≤ power t 300000 := (le_opNorm _ _).trans (by
    rw [sign_unit,mul_one]; exact (mat_op P).trans p)
  rw [evenField,real_inner_smul_left,inner_add_left]
  unfold outerField
  linarith only [g w m l,g (-w) (W.neg_mem m) (by rwa [norm_neg])]

end Sketch
end BGT.Gap.Power.Rotations
