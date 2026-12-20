/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TrialTest

/-! The sampling test on the next remaining space loses fewer than 160000 powers of the base in one round. -/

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

theorem residual_precision (big : 6000001 ≤ t) {z : ℝ} {j : ℕ}
    (h : invPower t 300005*z^2 ≤ (2*invPower t (j+160000))^2) :
    invPower t (j+160000)+z ≤ invPower t j := by
  have a : (2*z)^2 ≤ (invPower t j)^2 := by
    apply le_of_mul_le_mul_left _ (invPower_pos big 300005)
    rw [mul_pow] at h
    rw [mul_pow]
    have v : 16*(invPower t (j+160000))^2 ≤ invPower t 300005*(invPower t j)^2 := by
      rw [invPower_pow,invPower_pow,invPower_mul]
      exact invPower_gain big (by omega) (by norm_num)
    linarith only [v,h]
  have y := (le_abs_self _).trans (sq_le_sq.mp a)
  rw [abs_of_nonneg (invPower_pos big _).le] at y
  linarith only [y,invPower_gain big (by omega : j < j+160000) (by norm_num : (2:ℝ) ≤ 6000001)]

theorem SmoothField.residual_motion (h : SmoothField big k Y f) (v : k*t^280668 < t^300000)
    (p : ‖P‖ ≤ power t 300000) (q : LinearMap.range (mat P).toLinearMap ≤ W)
    (u : V ∈ Y) (r : ‖(op V-1)*W.starProjection‖ ≤ invPower t 2000000)
    (a : ‖z‖ = 1) {j : ℕ} (l : j ≤ 600000)
    (c : ‖Hᗮ.starProjection (Wᗮ.starProjection (adjoint (op V-1) z))‖ ≤ invPower t (j+160000))
    (good : ∀ w ∈ H ⊓ Qᗮ, invPower t 300005*‖w‖^2 ≤
      ⟪signedSample b (outerField (projected H f)) P,dyad w⟫) :
    let N := signedSample b (outerField (projected H f)) P
    ‖(H ⊓ (captured H Q N)ᗮ : Submodule ℝ F)ᗮ.starProjection
      (Wᗮ.starProjection (adjoint (op V-1) z))‖ ≤ invPower t j := by
  have cut := captured_norm (invPower_pos big _) good
    (h.trial_test b v p q u r a (invPower_mono big (by omega)) c _)
  exact (remaining_norm (captured_le H Q _) _).trans
    ((add_le_add_left c _).trans (residual_precision big cut))

end Sketch
end BGT.Gap.Power.Rotations
