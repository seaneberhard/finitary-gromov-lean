/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EarlyCluster
public import PowerGap.FilterCard
public import PowerGap.JetSizes
public import PowerGap.PairBudget
public import PowerGap.TestCost

/-! Parameters of the first, short interval and the rank of its exceptional subspaces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a : ℕ}

def arcLength (t : ℕ) : ℕ := 2^(t^85140)
def arcThreshold (t e : ℕ) := invPower t ((e-150540)/2)
def arcRadius (t : ℕ) := (tower t 21401)⁻¹
def startRadius (t : ℕ) := (tower t 21400)⁻¹

theorem arcLength_pos (t : ℕ) : 0 < arcLength t := pow_pos (by decide) _

theorem arcLength_cast (t : ℕ) : (arcLength t:ℝ) = tower t 85140 := by
  rw [arcLength,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem arcThreshold_pos (big : 600001 ≤ t) (e : ℕ) : 0 < arcThreshold t e :=
  invPower_pos big _

theorem arcThreshold_small (big : 600001 ≤ t) (lo : 236247 ≤ e) :
    arcThreshold t e ≤ 1/100 :=
  (invPower_tiny big (by omega : 1 ≤ (e-150540)/2)).trans (by norm_num)

theorem arcThreshold_gap (big : 600001 ≤ t) (lo : 236247 ≤ e) :
    arcThreshold t e ^2 ≤ invPower t 31890 ^2/4 := by
  rw [arcThreshold,sq,sq,invPower_mul,invPower_mul,le_div_iff₀ (by norm_num : (0:ℝ)<4),
    mul_comm]
  exact invPower_gain big (by omega) (by norm_num)

theorem arcThreshold_few (big : 600001 ≤ t) (lo : 236247 ≤ e)
    (dim : d ≤ t^(e+1)) :
    3000*((d:ℝ)*arcThreshold t e ^2) ≤ ((t^151200:ℕ):ℝ) := by
  have h : (d:ℝ) ≤ power t (e+1) := by unfold power; exact_mod_cast dim
  change _ ≤ power t 151200
  rw [arcThreshold,sq,invPower_mul,← mul_assoc,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),power_mul]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (power_gain big (by omega) (by norm_num))

theorem arcThreshold_space (big : 600001 ≤ t) (lo : 236247 ≤ e)
    (rank : t^e ≤ d) : 1024*t^151200 ≤ d := by
  calc
    _ ≤ t*t^151200 := Nat.mul_le_mul_right _ (by omega)
    _ = t^151201 := (pow_succ' _ _).symm
    _ ≤ t^e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := rank

end Sketch
end BGT.Gap.Power.Rotations
