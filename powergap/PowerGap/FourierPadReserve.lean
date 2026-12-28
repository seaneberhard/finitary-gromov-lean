/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLongRoom

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 4000000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

theorem long_bound (big : 6000001 ≤ t) (d : ℕ) {δ : ℝ} (a : invPower t 357000 ≤ δ) :
    priceAt d (t^580000) (longPrecision t) (longPrecision t) δ ≤ 5*d*δ := by
  obtain ⟨x,y⟩ := long_high_power big (le_refl (t^580000))
  have z := Nat.cast_nonneg (α := ℝ) d
  unfold priceAt
  linarith only [mul_le_mul_of_nonneg_left (x.trans a) z,
    mul_le_mul_of_nonneg_left (y.trans a) z]

theorem LongSizes.room (b : LongSizes d t k h) (base : divisorBase ≤ t) (low : t^1000000 ≤ d) :
    PadCost d k (t^355000) (t^580000) h (t^283000)
      (longPrecision t) (longPrecision t) (invPower t 284000) (invPower t 357000)
      (longError t d) := by
  have big := divisorBase_start.trans base
  have p := longPrecision_pos t
  have u := invPower_pos big 357000
  have q := invPower_pos big 284000
  have tp : 0 < t := by omega
  have dn := Nat.cast_nonneg (α := ℝ) d
  refine ⟨fun _ => b.inputs base,p.le,p.le,q.le,u.le,?_,?_,?_⟩
  · linarith only [(long_error big).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))]
  · have e : ((t^580000:ℕ):ℝ) ≤ d*invPower t 357000 := by
      rw [invPower,le_mul_inv_iff₀ (power_pos big _)]
      unfold power
      exact_mod_cast (pow_add t 580000 357000).symm.le.trans
        ((Nat.pow_le_pow_right tp (by decide)).trans low)
    unfold longError
    linarith only [e,long_bound big d le_rfl,mul_nonneg dn u.le]
  have c : invPower t 357000 ≤ invPower t 284000 := by
    apply (inv_le_inv₀ (power_pos big _) (power_pos big _)).mpr
    unfold power
    exact_mod_cast (Nat.pow_le_pow_right tp (by decide : 284000 ≤ 357000))
  apply (mul_le_mul_of_nonneg_left (long_bound big d c) (Nat.cast_nonneg _)).trans
  have w : ((t^283000:ℕ):ℝ)*20*invPower t 284000 ≤ 1 := by
    rw [invPower,mul_inv_le_iff₀ (power_pos big _),one_mul]
    unfold power
    exact_mod_cast (Nat.mul_le_mul_left (t^283000) (by omega : 20 ≤ t)).trans
      ((pow_succ t 283000).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  linarith only [mul_le_mul_of_nonneg_left w dn]

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
