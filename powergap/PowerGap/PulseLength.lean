/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseConstants

/-! Include all successive commutator letters in the digit cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


variable {h : ℕ}

def pulseLength (t e q j : ℕ) :=
  3*(16^(t^97800+1)*(2*orbitLength t q j)) * (digitRank t e*digitBase t e)

theorem pulse_factor (big : 600001 ≤ t) : 16^(t^97800+1) ≤ 2^(t^97801) := by
  rw [show (16:ℕ)=2^4 by decide,← pow_mul]
  have v := pow_pos (by omega : 0 < t) 97800
  rw [pow_succ' t 97800]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 4*(t^97800+1) ≤ 8*t^97800) (Nat.mul_le_mul_right _ (by omega))

theorem pulse_upper (big : 600001 ≤ t) (a₀ : 202396 ≤ e) (b₀ : e ≤ 300000) (q : ℕ)
    (step : j ≤ t^131174) :
    pulseLength t e q j ≤ 2^(t^131434)*(q+1) := by
  have a : 6*(digitRank t e*digitBase t e) ≤ 2^(t^97801) := by
    have v := tower_times big (tower_up big 3 (by decide) (by norm_num : (6:ℝ) ≤ 80000))
      (digit_count big b₀) (by decide : 3 < 97801) (by omega) (Nat.cast_nonneg _)
    unfold tower at v
    exact_mod_cast v
  have f : 16^(t^97800+1)*(6*(digitRank t e*digitBase t e)) ≤ 2^(t^97802) := by
    apply (Nat.mul_le_mul (pulse_factor big) a).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by decide) (by decide))
  refine le_trans ?_ ((Nat.mul_le_mul f (orbit_upper big q step)).trans ?_)
  · unfold pulseLength
    exact le_of_eq (by ring)
  rw [← Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by decide) (by decide)))

theorem pulse_limit (big : 600001 ≤ t) (a₀ : 202396 ≤ e) (b₀ : e ≤ 300000) (len : q ≤ 2^(t^202190)) (step : j ≤ t^131174) :
    2*pulseLength t e q j ≤ 2^(t^202250) := by
  have p : 1 ≤ (2:ℕ)^(t^202190) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^202190) := by omega
  refine (Nat.mul_le_mul_left 2 (pulse_upper big a₀ b₀ q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 131434 < 202191)
    (by decide : 202190 < 202191)
  have f : t^202191 + 2 ≤ t^202250 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 202191 < 202250) (by decide : 1 < 202250)
  omega

theorem pulse_width (big : 600001 ≤ t) (a₀ : 202396 ≤ e) (b₀ : e ≤ 300000) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 131449)⁻¹) (step : j ≤ t^131174) :
    adjustedWidth t i h (pulseLength t e q j) ≤ (tower t 131434)⁻¹ := by
  have r : tower t 131449 ≤ ((↑(2^(t^202250):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 131449 ≤ 202250)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  have k : (↑(pulseLength t e q j):ℝ) ≤ tower t 131434*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast pulse_upper big a₀ b₀ q step
  have g : pulseLength t e q j * blockTrack t i h ≤ tower t 131434 * (2*(tower t 131449)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right k (track_positive big _ _).le).trans ?_
    rw [mul_assoc,add_mul,one_mul,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact small_margin (tower_big big _ (by decide)) (tower_raise big (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
