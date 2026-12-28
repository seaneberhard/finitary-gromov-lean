/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadMiddleInputs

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

def middlePrecision (t : ℕ) := (tower t 960000)⁻¹

theorem middlePrecision_pos (t : ℕ) : 0 < middlePrecision t := inv_pos.mpr (tower_pos _ _)
theorem middle_error (big : 6000001 ≤ t) :
    4*(((t^355000:ℕ):ℝ)*middlePrecision t+middlePrecision t) ≤ (tower t 959999)⁻¹ := by
  have tp : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^355000 := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc]
  apply charge_step big
  refine le_trans (b := (t:ℝ)^(355000+1)) ?_
    ((natural_bound big _ (by decide)).trans (tower_mono big (by decide)))
  rw [pow_succ' (t:ℝ) 355000]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^355000)
  linarith

theorem middle_high_power (big : 6000001 ≤ t) (high : r ≤ t^355000) :
    (r:ℝ)*middlePrecision t ≤ invPower t 180000 ∧
    (r:ℝ)*(r*middlePrecision t+middlePrecision t) ≤ invPower t 180000 := by
  have tp : 0 < t := by omega
  have a : r*(r+1)*t^180000 ≤ t^890001 := by
    have w : r+1 ≤ t^355001 := by
      have h := Nat.mul_le_mul_right (t^355000) (by omega : 2 ≤ t)
      rw [pow_succ']
      have := pow_pos tp 355000
      omega
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul high w)).trans_eq ?_
    rw [←pow_add,←pow_add]
  have h : (r:ℝ)*(r*middlePrecision t+middlePrecision t) ≤ invPower t 180000 := by
    rw [←add_one_mul,←mul_assoc,middlePrecision,invPower,mul_inv_le_iff₀ (tower_pos _ _),
      ←mul_le_mul_iff_right₀ (power_pos big 180000),←mul_assoc _ (power t 180000)⁻¹,mul_inv_cancel₀ (power_pos big _).ne',one_mul,
      mul_comm (power t 180000)]
    refine le_trans ?_ ((polynomial_le_tower big (by decide : 890001 ≤ 10000000) 3 le_rfl).trans
      (tower_mono big (by decide)))
    change (r:ℝ)*(r+1)*((t^180000:ℕ):ℝ) ≤ ((t^890001:ℕ):ℝ)
    exact_mod_cast a
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (middlePrecision_pos t).le)) (Nat.cast_nonneg _)).trans h,h⟩

theorem MiddleSizes.room (b : MiddleSizes d t k h) (base : divisorBase ≤ t) :
    JetCost d k (t^177500) (t^355000) h (middlePrecision t) (middlePrecision t)
      (invPower t 180000) (middleError t d) := by
  have big := divisorBase_start.trans base
  have p := middlePrecision_pos t
  have u := invPower_pos big 180000
  refine ⟨fun _ => b.inputs base,p.le,p.le,u.le,?_,?_⟩
  · linarith only [(middle_error big).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))]
  obtain ⟨a,c⟩ := middle_high_power big (le_refl (t^355000))
  have z := Nat.cast_nonneg (α := ℝ) d
  unfold middleError
  linarith only [mul_le_mul_of_nonneg_left a z,mul_le_mul_of_nonneg_left c z,mul_nonneg z u.le]

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
