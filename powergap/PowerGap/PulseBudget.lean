/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseMargins
public import PowerGap.PulseControl

/-! Choice of starting and stopping radii for the commutator iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem pulse_cut (big : 6000001 ≤ t) (start : 1869999 ≤ e) (scale : BlockScale t d e) (rk : w ≤ t^(splitSize t d))
    (dim : d ≤ t^3000001) :
    PulseCut t d w (t^811602) (digitRank t e) (digitBase t e) (t^(e-2))
      (tower t 12) (tower t 816060)⁻¹ (tower t 811602)⁻¹ (tower t 816310)⁻¹ := by
  obtain ⟨x,y,u⟩ := pulse_parameters big dim
  obtain ⟨a,b⟩ := digit_dimensions big scale rk
  exact ⟨inv_pos.mpr (tower_pos _ _),
    inv_anti₀ (tower_pos _ _) (tower_mono big (by decide)),
    inv_le_one_of_one_le₀ (tower_one _ _),(mul_inv_cancel₀ (tower_pos t 811602).ne').symm.le,
    inv_nonneg.mpr (tower_pos _ _).le,x,y,u,pulse_fourth big dim,
    pulse_digits big start scale.hi,a,b⟩

theorem pulse_room (big : 6000001 ≤ t) (scale : BlockScale t d e) (rk : w ≤ t^(splitSize t d)) :
    12*(w+20) < d := by
  have h := scale.lo
  have b := scale.remaining
  have p : 1 ≤ t^(splitSize t d) := one_le_pow₀ (by omega)
  refine lt_of_lt_of_le ?_ scale.lower
  refine (show 12*(w+20) < 300*t^(splitSize t d) by omega).trans_le ?_
  exact (Nat.mul_le_mul_right _ (by omega : 300 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
