/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CoverMargin

/-! The longer test still applies to products of mesh elements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace Sketch

set_option exponentiation.threshold 25000000
variable {p x y : ℝ} {t i h q j n : ℕ}

theorem product_slack (a : 80000 ≤ x) (b : x^103 ≤ y) (small : p ≤ x) (hp : 0 < p) :
    16*(x*(2*y⁻¹)*p)+2*y⁻¹ ≤ (p^100)⁻¹ := by
  have xp := hp.trans_le small
  have yp := (pow_pos xp 103).trans_le b
  have l : 1 ≤ x^2 := one_le_pow₀ (by linarith only [a])
  have m : 32*x*p+2 ≤ 34*x^2 := by
    nlinarith only [l,mul_le_mul_of_nonneg_left small xp.le]
  rw [show 16*(x*(2*y⁻¹)*p)+2*y⁻¹ = (32*x*p+2)*y⁻¹ by ring,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ yp (pow_pos hp _),one_mul]
  calc
    _ ≤ 34*x^2*x^100 := by gcongr
    _ = 34*x^102 := by ring
    _ ≤ x*x^102 := mul_le_mul_of_nonneg_right (by linarith only [a]) (by positivity)
    _ = x^103 := (pow_succ' _ _).symm
    _ ≤ _ := b

theorem product_limit (big : 6000001 ≤ t) (len : q ≤ 2^(t^1512363)) (step : j ≤ t^766580)
    (span : n ≤ 2^(t^766684)) :
    2*(orbitLength t q j*n) ≤ 2^(t^1512375) := by
  have p : 1 ≤ (2:ℕ)^(t^1512363) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^1512363) := by omega
  have l := (orbit_upper big q step).trans (Nat.mul_le_mul_left _ a)
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul l span)).trans ?_
  rw [← pow_succ',← pow_add,← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 766684 < 1512364)
    (by decide : 1512363 < 1512364)
  have f := power_add (by omega : 2 ≤ t) (by decide : 1512364 < 1512365)
    (by decide : 766684 < 1512365)
  have z := power_add (by omega : 2 ≤ t) (by decide : 1512365 < 1512375)
    (by decide : 1 < 1512375)
  rw [pow_one] at z
  omega

theorem product_width (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 766753)⁻¹) (step : j ≤ t^766580)
    (np : 0 < n) (span : n ≤ 2^(t^766684)) :
    adjustedWidth t i h (orbitLength t q j*n) ≤ ((n:ℝ)^100)⁻¹ := by
  have r : tower t 766753 ≤ ((↑(2^(t^1512375):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 766753 ≤ 1512375)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  have sn : (n:ℝ) ≤ tower t 766684 := by unfold tower; exact_mod_cast span
  unfold adjustedWidth
  rw [Nat.cast_mul,mul_assoc (16:ℝ),mul_right_comm _ (n:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (length_margin big hi st error step) (Nat.cast_nonneg n))
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact product_slack (tower_big big _ (by decide)) (tower_raise big (by decide) (by omega))
    sn (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
