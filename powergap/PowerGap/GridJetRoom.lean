/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.GridJetInputs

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

def jetPrecision (t : ℕ) := (tower t 950000)⁻¹

theorem jetPrecision_pos (t : ℕ) : 0 < jetPrecision t := inv_pos.mpr (tower_pos _ _)
theorem jet_error (big : 6000001 ≤ t) :
    4*(((t^555000:ℕ):ℝ)*jetPrecision t+jetPrecision t) ≤ (tower t 949999)⁻¹ := by
  have tp : (8:ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have one : (1:ℝ) ≤ (t:ℝ)^555000 := one_le_pow₀ (by linarith)
  rw [Nat.cast_pow,←add_one_mul,←mul_assoc]
  apply charge_step big
  refine le_trans (b := (t:ℝ)^(555000+1)) ?_
    ((natural_bound big _ (by decide)).trans (tower_mono big (by decide)))
  rw [pow_succ' (t:ℝ) 555000]
  have a := mul_le_mul_of_nonneg_right tp (by positivity : 0 ≤ (t:ℝ)^555000)
  linarith

theorem jet_high_power (big : 6000001 ≤ t) (high : r ≤ t^555000) :
    (r:ℝ)*jetPrecision t ≤ invPower t 280000 ∧
    (r:ℝ)*(r*jetPrecision t+jetPrecision t) ≤ invPower t 280000 := by
  have tp : 0 < t := by omega
  have a : r*(r+1)*t^280000 ≤ t^1390001 := by
    have w : r+1 ≤ t^555001 := by
      have h := Nat.mul_le_mul_right (t^555000) (by omega : 2 ≤ t)
      rw [pow_succ']
      have := pow_pos tp 555000
      omega
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul high w)).trans_eq ?_
    rw [←pow_add,←pow_add]
  have h : (r:ℝ)*(r*jetPrecision t+jetPrecision t) ≤ invPower t 280000 := by
    rw [←add_one_mul,←mul_assoc,jetPrecision,invPower,mul_inv_le_iff₀ (tower_pos _ _),
      ←mul_le_mul_iff_right₀ (power_pos big 280000),←mul_assoc _ (power t 280000)⁻¹,mul_inv_cancel₀ (power_pos big _).ne',one_mul,
      mul_comm (power t 280000)]
    refine le_trans ?_ ((polynomial_le_tower big (by decide : 1390001 ≤ 10000000) 3 le_rfl).trans
      (tower_mono big (by decide)))
    change (r:ℝ)*(r+1)*((t^280000:ℕ):ℝ) ≤ ((t^1390001:ℕ):ℝ)
    exact_mod_cast a
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (jetPrecision_pos t).le)) (Nat.cast_nonneg _)).trans h,h⟩

theorem JetSizes.room (b : JetSizes d t k h) (base : divisorBase ≤ t) :
    JetCost d k (t^277500) (t^555000) h (jetPrecision t) (jetPrecision t)
      (invPower t 280000) (jetError t d) := by
  have big := divisorBase_start.trans base
  have p := jetPrecision_pos t
  have u := invPower_pos big 280000
  refine ⟨fun _ => b.inputs base,p.le,p.le,u.le,?_,?_⟩
  · linarith only [(jet_error big).trans (inv_le_one_of_one_le₀ (tower_ge_one _ _))]
  obtain ⟨a,c⟩ := jet_high_power big (le_refl (t^555000))
  have z := Nat.cast_nonneg (α := ℝ) d
  unfold jetError
  linarith only [mul_le_mul_of_nonneg_left a z,mul_le_mul_of_nonneg_left c z,mul_nonneg z u.le]

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
