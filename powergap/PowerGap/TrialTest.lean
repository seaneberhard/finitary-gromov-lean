/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CapturedNorm

/-! Test a projected sample using the original record and the error retained from earlier rounds. -/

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

variable {H Z : Submodule ℝ F} {η : ℝ} {w : F}

theorem projected_pairing (w : F) (v : ‖y‖ ≤ 1) (h : ⟪dyad y,dyad z⟫ ≤ ε^2)
    (m : ‖Hᗮ.starProjection z‖ ≤ ε) (η : ℝ) :
    ⟪dyad (H.starProjection y),trial H η w z⟫ ≤ (2*ε)^2 := by
  have p := (norm_nonneg _).trans m
  rw [dyad_inner] at h
  have a := sq_le_sq.mp h
  rw [abs_of_nonneg p] at a
  refine trial_dyad _ ?_ _
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr
    (H.starProjection_apply_mem z)]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*ε)]
  have b := (abs_real_inner_le_norm y (Hᗮ.starProjection z)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) v).trans m)
  rw [starProjection_orthogonal_val,inner_sub_right] at b
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem SmoothField.trial_test (h : SmoothField big k Y f) (v : k*t^280668 < t^300000)
    (p : ‖P‖ ≤ power t 300000) (q : LinearMap.range (mat P).toLinearMap ≤ W)
    (u : V ∈ Y) (r : ‖(op V-1)*W.starProjection‖ ≤ invPower t 2000000)
    (a : ‖z‖ = 1) (l : invPower t 789997 ≤ ε)
    (c : ‖Hᗮ.starProjection (Wᗮ.starProjection (adjoint (op V-1) z))‖ ≤ ε)
    (η : ℝ) (y : F) :
    ⟪signedSample b (outerField (projected H f)) P,
      trial H η y (Wᗮ.starProjection (adjoint (op V-1) z))⟫ ≤ (2*ε)^2 := by
  have g (w : F) (m : w ∈ W) (d : ‖w‖ ≤ power t 300000) :=
    projected_pairing y (h.bound w) ((residual_pairing big a r (h.on_record v u r m d)
      (h.bound w)).trans (pow_le_pow_left₀ (invPower_pos big _).le l 2)) c η
  rw [signedSample,finiteAvg_inner]
  refine expect_le univ_nonempty fun i _ => ?_
  let w := mat P (signDirection b i)
  have m : w ∈ W := q ⟨signDirection b i,rfl⟩
  have d : ‖w‖ ≤ power t 300000 := (le_opNorm _ _).trans (by
    rw [sign_unit,mul_one]; exact (mat_op P).trans p)
  rw [evenField,real_inner_smul_left,inner_add_left]
  unfold outerField projected
  linarith only [g w m d,g (-w) (W.neg_mem m) (by rwa [norm_neg])]

end Sketch
end BGT.Gap.Power.Rotations
