/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCellPower
public import PowerGap.FrontGridLast

/-! All backward steps fit in the adjusted product window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_shrink (big : 120000000 ≤ t) :
    4^t ≤ heightN t 22670000 := by
  have a : 4 ≤ heightN t 4 := height_const big (by decide) (by decide)
  exact (Nat.pow_le_pow_left a t).trans (height_raise big (by decide) le_rfl)

theorem grid_span (big : 120000000 ≤ t) :
    (4^t*heightN t 22670000)^t ≤ heightN t 22700000 := by
  have a := Nat.mul_le_mul_right (heightN t 22670000) (grid_shrink big)
  rw [← sq] at a
  have b := a.trans (height_raise big (by decide : 22670000 < 22690000) (by omega))
  exact (Nat.pow_le_pow_left b t).trans (height_raise big (by decide) le_rfl)

def gridTheta (t : ℕ) : ℝ := (tower t 22675000)⁻¹

theorem grid_fine (big : 120000000 ≤ t) :
    gridTheta t ≤ ((heightN t 22670000:ℝ)^100)⁻¹ := by
  rw [height_cast]
  exact inv_anti₀ (pow_pos (tower_pos _ _) _) (tower_raise (by omega) (by decide) (by omega))

theorem grid_macro (big : 120000000 ≤ t) (s : ProbeSpace t) (lo : 3 ≤ j) :
    (tower t j)⁻¹ ≤ 1/10^160 := by
  have p : 0 < t := by omega
  have a : t ≤ heightN t j :=
    height_poly big (by rw [pow_one] : t ≤ t^1) (one_le_pow₀ p) lo
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  rw [← height_cast]
  exact_mod_cast s.large.trans a

end Front
end BGT.Gap.Power.Rotations
