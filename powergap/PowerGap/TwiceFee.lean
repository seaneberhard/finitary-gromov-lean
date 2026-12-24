/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLines
public import PowerGap.AdaptiveOrder
public import PowerGap.RemovalBudget

/-! A second output cut squares only a polynomial displacement factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d : ℕ}

def halfDegree (t d : ℕ) := powerLength t d / 4 + 20

theorem twice_price (big : 6000001 ≤ t) (rank : t^1512396 ≤ d) :
    4000*(power t (halfDegree t d))^2*power t (splitSize t d) ≤ (d:ℝ) := by
  rw [mul_assoc,sq,power_mul,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 1512396).trans_le rank
  refine (power_gain big ?_ (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold halfDegree powerLength
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have alt := rank_alternative t d
  have lo := splitSize_lo t d
  omega

theorem twice_room (big : 6000001 ≤ t) (rank : t^1512396 ≤ d) :
    (power t (spreadDegree t d))^2 ≤ √(d:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [spread_degree_sq,sq,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 1512396).trans_le rank
  refine (power_mono big ?_).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))
  unfold powerLength
  omega

theorem twice_budget (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(1+8*(d:ℝ)^4)^2 ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 324 ≤ B := (by norm_num : (324:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (d:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (strong_dim big dim 4 (by decide)) _
  have u : 1+8*(d:ℝ)^4 ≤ 9*B^4 := by linarith only [k,one_le_pow₀ p (n := 4)]
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 9 ≤ t))
  change _ ≤ B^9
  rw [pow_succ' B 8]
  linarith only [pow_le_pow_left₀ (by positivity) u 2,mul_le_mul_of_nonneg_right q
    (show 0 ≤ B^8 by positivity)]

end Sketch
end BGT.Gap.Power.Rotations
