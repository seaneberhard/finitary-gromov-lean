/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLongStrong
public import PowerGap.FourierPadMiddleStrong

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

theorem triple_reserve (big : 6000001 ≤ t) {C : ℝ} (cp : 0 ≤ C)
    (ct : C ≤ tower t 229001 ^ d) :
    invPower t 11^(d*t^230000) * C ≤ invPower t 11^(d*t^229500) := by
  have tp : 0 < t := by omega
  have v : 0 < invPower t 11 := invPower_pos big _
  have z : 2 ≤ (invPower t 11)⁻¹ := by
    rw [invPower,inv_inv,power]
    exact_mod_cast le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)
  have j : (invPower t 11)⁻¹ ^ (d*t^229500) ≤ tower t 229503 ^ d := by
    rw [mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
      (radius_base big) _).trans_eq (tower_raise t 3 229500)) _
  have z' : invPower t 11 ≤ (2:ℝ)⁻¹ := by
    simpa using (inv_anti₀ (by norm_num) z)
  have a : invPower t 11^(d*t^230000) ≤ (tower t 230000 ^ d)⁻¹ := by
    rw [tower,←pow_mul,mul_comm _ d,←inv_pow]
    exact pow_le_pow_left₀ v.le z' _
  refine le_trans (mul_le_mul_of_nonneg_right a cp) ?_
  rw [inv_mul_le_iff₀ (pow_pos (tower_pos t 230000) d),mul_comm _ (invPower t 11 ^ _),
    ← inv_mul_le_iff₀ (by positivity),←inv_pow]
  have q := ct.trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 229001 ≤ 229503)) d)
  refine (mul_le_mul j q cp (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)
    ((tower_join big 229503).trans (tower_mono big (by decide))) _

theorem triple_degree {b c : ℕ} (big : 6000001 ≤ t) (v : MiddleSizes d t k h)
    (v' : LongSizes d t b c) :
    orderDegree (d*t^100) t (t^177500) (t^12) + 264980*(k*t^355000) +
      264980*(b*t^580000) ≤ d*t^229002 := by
  have a := (v.degree big).trans
    (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by decide : 178002 ≤ 229001)))
  refine (add_le_add a (v'.degree big)).trans ?_
  rw [←two_mul,mul_left_comm,pow_succ' t 229001]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (by omega))

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
