/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridPrecision

/-! Resolution relative to the inverse polynomial commutator test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_radius (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^58260000) :
    gridTheta t ≤ ((10:ℝ)^11*(d:ℝ)^5)⁻¹ := by
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  apply inv_anti₀ (by positivity)
  have c : (10:ℝ)^11 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 10^11 ≤ t)
  have y : (t:ℝ) ≤ tower t 4 := by
    rw [← height_cast]
    exact_mod_cast height_poly big (by rw [pow_one] : t ≤ t^1)
      (one_le_pow₀ (by omega : 1 ≤ t)) (by decide : 3 ≤ 4)
  have u : (d:ℝ)^5 ≤ tower t 4 := by
    simpa only [one_mul] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 5+1 ≤ t)
  refine (mul_le_mul (c.trans y) u (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) (by decide) (by omega)

end Front
end BGT.Gap.Power.Rotations
