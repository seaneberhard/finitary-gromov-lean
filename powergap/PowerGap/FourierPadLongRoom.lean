/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLongInputs

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 960000

set_option exponentiation.threshold 20000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

def longPrecision (t : ℕ) := (tower t 960000)⁻¹

theorem longPrecision_pos (t : ℕ) : 0 < longPrecision t := inv_pos.mpr (tower_pos _ _)
theorem long_error (big : 6000001 ≤ t) :
    4*(((t^580000:ℕ):ℝ)*longPrecision t+longPrecision t) ≤ (tower t 959999)⁻¹ := by
  have tp : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^580000 := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc]
  apply charge_step big
  refine le_trans (b := (t:ℝ)^(580000+1)) ?_
    ((natural_bound big _ (by decide)).trans (tower_mono big (by decide)))
  rw [pow_succ' (t:ℝ) 580000]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^580000)
  linarith

theorem long_high_power (big : 6000001 ≤ t) (high : r ≤ t^580000) :
    (r:ℝ)*longPrecision t ≤ invPower t 357000 ∧
    (r:ℝ)*(r*longPrecision t+longPrecision t) ≤ invPower t 357000 := by
  have tp : 0 < t := by omega
  have a : r*(r+1)*t^357000 ≤ t^1517001 := by
    have w : r+1 ≤ t^580001 := by
      have h := Nat.mul_le_mul_right (t^580000) (by omega : 2 ≤ t)
      rw [pow_succ']
      have := pow_pos tp 580000
      omega
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul high w)).trans_eq ?_
    rw [←pow_add,←pow_add]
  have h : (r:ℝ)*(r*longPrecision t+longPrecision t) ≤ invPower t 357000 := by
    rw [←add_one_mul,←mul_assoc,longPrecision,invPower,mul_inv_le_iff₀ (tower_pos _ _),
      ←mul_le_mul_iff_right₀ (power_pos big 357000),←mul_assoc _ (power t 357000)⁻¹,mul_inv_cancel₀ (power_pos big _).ne',one_mul,
      mul_comm (power t 357000)]
    refine le_trans ?_ ((polynomial_le_tower big (by decide : 1517001 ≤ 10000000) 3 le_rfl).trans
      (tower_mono big (by decide)))
    change (r:ℝ)*(r+1)*((t^357000:ℕ):ℝ) ≤ ((t^1517001:ℕ):ℝ)
    exact_mod_cast a
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (longPrecision_pos t).le)) (Nat.cast_nonneg _)).trans h,h⟩

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
