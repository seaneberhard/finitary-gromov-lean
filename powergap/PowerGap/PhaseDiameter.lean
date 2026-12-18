/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelCost

/-! A cell of almost projective scalars has small ordinary diameter after recording just one complex number per label. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

variable [Nontrivial E]

theorem phase_near (big : 600001 ≤ t) (p : ScalarList J K) (U : Rot E)
    (near : 1-bias J U ≤ invPower t 65950) :
    ‖frame (deviation J U)‖ ≤ invPower t 101 := by
  apply le_of_sq_le_sq _ (invPower_pos big _).le
  rw [deviation_square p,sq (invPower t 101),invPower_mul]
  have slack := invPower_gain big (by decide : 101+101 < 65950) (by norm_num : (2:ℝ) ≤ 600001)
  nlinarith only [near,slack,sq_nonneg (1-bias J U)]

theorem phase_diameter (big : 600001 ≤ t) (p : ScalarList J K)
    (x : 1-bias J U ≤ invPower t 65950) (y : 1-bias J V ≤ invPower t 65950)
    (gap : ‖rotTrace J U-rotTrace J V‖ ≤ ((2:ℝ)^(t^4))⁻¹) :
    separation U V ≤ invPower t 100/2 := by
  let m := fun X => scaleMatrix J (rotTrace J X)
  have c := (frame_small (m U-m V)).trans
    ((scale_difference (scalar_cases p).1 _ _).trans gap)
  have a := phase_near big p U x
  have b := phase_near big p V y
  rw [deviation,frame_sub] at a b
  rw [frame_sub] at c
  have q : ((2:ℝ)^(t^4))⁻¹ ≤ invPower t 101 :=
    (inv_le_inv₀ (tower_pos _ _) (power_pos big _)).mpr
      (polynomial_le_tower big (by decide) _ (by decide))
  have r := (norm_sub_le_norm_sub_add_norm_sub (frame (op U)) (frame (m U)) (frame (op V))).trans
    (add_le_add a ((norm_sub_le_norm_sub_add_norm_sub _ (frame (m V)) _).trans
      (add_le_add (c.trans q) ((norm_sub_rev _ _).le.trans b))))
  have gain := invPower_gain big (by decide : 100 < 101) (by norm_num : (6:ℝ) ≤ 600001)
  exact r.trans (by linarith only [gain])

end Sketch
end BGT.Gap.Power.Rotations
