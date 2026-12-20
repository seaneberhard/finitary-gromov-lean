/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianReach

/-! A global substitute for the unit Gaussian direction. Clipping at the root mean square radius removes all divisions near the origin. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

def radial (r : ℝ) (g : F) := (max r ‖g‖)⁻¹ • g

omit [InnerProductSpace ℝ F] in
theorem radial_pos (p : 0 < r) (g : F) : 0 < max r ‖g‖ :=
  p.trans_le (le_max_left _ _)

theorem radial_norm (p : 0 < r) (g : F) : ‖radial r g‖ = ‖g‖ / max r ‖g‖ := by
  rw [radial,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (radial_pos p _)).le,div_eq_inv_mul]

theorem radial_small (p : 0 < r) (g : F) : ‖radial r g‖ ≤ 1 := by
  rw [radial_norm p,div_le_one (radial_pos p _)]
  exact le_max_right _ _

theorem radial_rot (r : ℝ) (g : F) (V : Rot F) : radial r (V g) = V (radial r g) := by
  rw [radial,radial,V.norm_map,map_smul]

theorem radial_cont (p : 0 < r) : Continuous (radial (F := F) r) := by
  unfold radial
  exact ((continuous_const.max continuous_norm).inv₀
    (fun g => (radial_pos p g).ne')).smul continuous_id

theorem radial_scale (p : 0 < r) (g : F) : (max r ‖g‖) • radial r g = g := by
  rw [radial,smul_inv_smul₀ (radial_pos p _).ne']

theorem radial_move (p : 0 < r) (g h : F) :
    r * ‖radial r g-radial r h‖ ≤ 2*‖g-h‖ := by
  have b : |max r ‖g‖-max r ‖h‖| ≤ ‖g-h‖ := by
    rw [max_comm r,max_comm r]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  refine (mul_le_mul_of_nonneg_right (le_max_left r ‖g‖) (norm_nonneg _)).trans ?_
  rw [← Real.norm_of_nonneg (radial_pos p g).le,← norm_smul,smul_sub,radial_scale p]
  have t : h-max r ‖g‖ • radial r h = (max r ‖h‖-max r ‖g‖) • radial r h := by
    rw [sub_smul,radial_scale p]
  refine (norm_sub_le_norm_sub_add_norm_sub _ h _).trans ?_
  rw [t,norm_smul,Real.norm_eq_abs,abs_sub_comm,two_mul]
  exact add_le_add le_rfl
    ((mul_le_of_le_one_right (abs_nonneg _) (radial_small p h)).trans b)

end Sketch
end BGT.Gap.Power.Rotations
