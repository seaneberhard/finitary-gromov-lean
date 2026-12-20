/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleLower

/-! On a recorded subspace the inputs move very little. Equivariance and the Lipschitz bound transfer this control to the values of the field. -/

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

theorem fine_mesh (big : 6000001 ≤ t) : (tower t 4)⁻¹ ≤ invPower t 2000000 := by
  refine (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr ?_
  rw [show 2000000 = 1000000*2 by decide,← power_pow]
  exact (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by decide) 3 (by decide)) _).trans (tower_raise big (by decide)
      (by omega))

theorem motion_slack (big : 6000001 ≤ t) (v : k*t^280668 < t^300000) :
    slack big k 104 ≤ invPower t 789999 := by
  rw [invPower,← one_div,le_div_iff₀ (power_pos big _),mul_comm]
  exact (slack_grows big k (by decide : 104 < 105)
    (polynomial_le_tower big (by decide) _ (by decide))).trans (weak_tiny big k v (by decide))

theorem recorded_motion (big : 6000001 ≤ t)
    (r : ‖D*W.starProjection‖ ≤ invPower t 2000000)
    (m : g ∈ W) (b : ‖g‖ ≤ power t 300000) :
    ‖D g‖ ≤ invPower t 1700000 := by
  have p := le_opNorm (D*W.starProjection) g
  change ‖D (W.starProjection g)‖ ≤ _ at p
  rw [starProjection_eq_self_iff.mpr m] at p
  refine p.trans ((mul_le_mul r b (norm_nonneg _) (invPower_pos big _).le).trans ?_)
  rw [mul_comm]
  exact power_inv_bound big (by decide)

theorem SmoothField.on_record (h : SmoothField big k Y f) (v : k*t^280668 < t^300000)
    (a : V ∈ Y) (r : ‖(op V-1)*W.starProjection‖ ≤ invPower t 2000000)
    (m : g ∈ W) (b : ‖g‖ ≤ power t 300000) :
    ‖(op V-1) (f g)‖ ≤ invPower t 789998 := by
  have u := h.move (V g) g
  have w : ‖V g-g‖ ≤ invPower t 1700000 := recorded_motion big r m b
  have d := (mul_le_mul_of_nonneg_left w
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) (power_pos big 910000).le)).trans
    (power_inv_gain big (by decide : 910000+789999 < 1700000) (by norm_num))
  change ‖V (f g)-f g‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (V g)) _).trans ?_
  linarith only [(h.rot _ a g).trans (motion_slack big v),u.trans d,
    invPower_gain big (by decide : 789998 < 789999) (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations
