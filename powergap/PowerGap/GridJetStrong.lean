/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetPrice

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

set_option exponentiation.threshold 20000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

theorem JetSizes.force (b : JetSizes d t k h) (big : 6000001 ≤ t) :
    tower t 278505 ^ d ≤ tower t 949999 ^ (h+1) := by
  have u : d*t^278505 ≤ (h+1)*t^949999 := by
    refine (Nat.mul_le_mul_right _ (b.card.large.trans (Nat.mul_le_mul_right _ b.large))).trans ?_
    rw [mul_assoc,mul_assoc,←pow_add,←pow_add]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by decide))
  rw [tower,tower,←pow_mul,←pow_mul,mul_comm _ d,mul_comm _ (h+1)]
  exact pow_le_pow_right₀ (by norm_num) u

theorem JetSizes.long (b : JetSizes d t k h) (big : 6000001 ≤ t) (dp : 0 < d) :
    2*jet_suppression k (t^555000) h (jetPrecision t) (jetPrecision t) ≤
      invPower t 11^(d*t^278500) := by
  have p := jetPrecision_pos t
  have c : 0 ≤ ceilingCost k (t^555000) := (Real.exp_pos _).le
  unfold jet_suppression
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (jet_error big) (h+1)) (by positivity : 0 ≤ 2*ceilingCost k (t^555000))).trans ?_
  have v : 0 < invPower t 11 := inv_pos.mpr (power_pos big _)
  have u := tower_pos t 949999
  rw [inv_pow,mul_inv_le_iff₀ (by positivity),←inv_mul_le_iff₀ (by positivity),←inv_pow]
  have l : (invPower t 11)⁻¹ ^ (d*t^278500) ≤ tower t 278503 ^ d := by
    rw [mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
      (radius_base big) _).trans_eq (tower_raise t 3 278500)) _
  have j : 2 ≤ tower t 278503 := le_trans (by norm_num : (2:ℝ) ≤ 128) (large_tower big (by decide))
  have a := j.trans (le_self_pow₀ (tower_ge_one _ _) dp.ne')
  have q := (b.ceiling big).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 278001 ≤ 278503)) d)
  have z (i : ℕ) : tower t i ^ d * tower t i ^ d ≤ tower t (i+1) ^ d := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)
      (tower_join big i) _
  have r := (mul_le_mul a q c (pow_nonneg (tower_pos _ _).le _)).trans (z _)
  have r' := l.trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 278503 ≤ 278504)) d)
  exact (mul_le_mul r' r (by positivity)
    (pow_nonneg (tower_pos _ _).le _)).trans ((z _).trans (b.force big))

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
