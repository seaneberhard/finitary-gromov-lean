/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldTransfer

/-! Numerical choices for the local record used in displacement descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
namespace ShortProbes
open Sketch

variable {n d h i m B t j k H J : ℕ}
set_option exponentiation.threshold 25000000

def deep (t : ℕ) := 2^(t^8+1)
def demand (t H : ℕ) := (t^8+1)*(4*12^H)

theorem deep_resolution (t H : ℕ) :
    fine (deep t) H = ((2:ℝ)^demand t H)⁻¹ := by
  simp only [fine, tolerance, level, deep, demand, Nat.cast_pow, Nat.cast_ofNat,
    ← inv_pow, ← pow_mul]
  congr 1
  ring

theorem inv_scaled (n i k : ℕ) : invPower (n^i) k = invPower n (i*k) := by
  simp only [invPower,power,pow_mul]

theorem demand_low (big : 6000001 ≤ t) (H : ℕ) :
    t*(60*120) ≤ demand t H := by
  unfold demand
  have s : 0 < 4*12^H := by positivity
  calc
    _ ≤ t*t := Nat.mul_le_mul_left _ (by omega)
    _ ≤ t^8 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ s)

theorem demand_high (big : 6000001 ≤ t) (steps : 2*(separationIndex H+1) ≤ t) :
    demand t H ≤ t^10 := by
  have s : 4*12^H ≤ t := by unfold separationIndex at steps; omega
  have u : t^8+1 ≤ t^9 := by
    rw [pow_succ]
    have h : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
    exact (show t^8+1 ≤ t^8*2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.mul_le_mul u s).trans_eq (pow_succ t 9).symm

theorem deep_strong (big : 6000001 ≤ t) (hi : n ≤ 2^t) (nn : 6000001 ≤ n) (H : ℕ) :
    fine (deep t) H ≤ invPower (n^60) 120 := by
  rw [deep_resolution, inv_scaled]
  unfold invPower power
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Nat.cast_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply Nat.cast_le.mpr
  exact (Nat.pow_le_pow_left hi _).trans
    ((pow_mul 2 t _).symm.trans_le (Nat.pow_le_pow_right (by decide) (demand_low big H)))

theorem deep_reached (big : 6000001 ≤ t) (nn : 6000001 ≤ n)
    (steps : 2*(separationIndex H+1) ≤ t) :
    4*invPower n (100*t^10) ≤ fine (deep t) H := by
  have p : 1 ≤ t^10 := Nat.one_le_pow _ _ (by omega)
  have a := invPower_gain nn (by omega : t^10 < 100*t^10) (by norm_num : (4:ℝ) ≤ 6000001)
  refine a.trans ?_
  rw [deep_resolution]
  unfold invPower power
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Nat.cast_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact Nat.cast_le.mpr ((Nat.pow_le_pow_left (by omega : 2 ≤ n) _).trans
    (Nat.pow_le_pow_right (by omega) (demand_high big steps)))

theorem base_near (nn : 6000001 ≤ n) : 2*invPower (n^60) 5 ≤ invPower n 100 := by
  rw [inv_scaled]
  exact invPower_gain nn (by decide) (by norm_num)

theorem prior_near (nn : 6000001 ≤ n) (words : m^H ≤ n^6) :
    ((m^H:ℕ):ℝ)*invPower (n^60) 116 ≤ invPower n 100 := by
  rw [inv_scaled]
  have a : ((m^H:ℕ):ℝ) ≤ power n 6 := Nat.cast_le.mpr words
  have b := power_inv_gain nn (by decide : 6+100 < 60*116) (by norm_num : (1:ℝ) ≤ 6000001)
  rw [one_mul] at b
  exact (mul_le_mul_of_nonneg_right a (invPower_pos nn _).le).trans b

end ShortProbes
end BGT.Gap.Power.Rotations
