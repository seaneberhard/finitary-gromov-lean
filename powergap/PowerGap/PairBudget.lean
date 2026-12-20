/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SpectralPeak

/-! Quantitative bounds for the two-slot covariance. The pairing error from an exceptional row space is smaller than the chosen spectral threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i h k j m d : ℕ} {x β : ℝ}

def threshold (t : ℕ) : ℝ := (↑(t^890000:ℕ):ℝ)⁻¹

theorem threshold_pos (big : 6000001 ≤ t) : 0 < threshold t := by
  have tp : 0 < t := by omega
  unfold threshold
  positivity

theorem threshold_small (big : 6000001 ≤ t) : threshold t ≤ 1 := by
  have tp : 1 ≤ t := by omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (one_le_pow₀ tp : 1 ≤ t^890000))

theorem polynomial_le_tower (big : 6000001 ≤ t) (l : k ≤ 10000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 10000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem pair_rank (big : 6000001 ≤ t) (dim : t^1899996 ≤ d) :
    4*(8*t^(splitSize t d)) ≤ d := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 4*8 ≤ t)).trans
    ((pow_succ' t (splitSize t d)).symm.le.trans (split_power big dim (by omega)))

theorem pair_tail (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    √(d:ℝ)*(4*(tower t 4)⁻¹) ≤ threshold t/2 := by
  have tp : 1 ≤ t := by omega
  have q : 8*t^3000001*t^890000 ≤ t^3890002 := by
    rw [mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans_eq (pow_succ' _ _).symm
  have hm : (8:ℝ)*↑(t^3000001:ℕ)*↑(t^890000:ℕ) ≤ tower t 4 :=
    le_trans (by exact_mod_cast q) (polynomial_le_tower big (by decide) 4 (by decide))
  have r : √(d:ℝ) ≤ (↑(t^3000001:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast dim.trans (le_self_pow₀ (one_le_pow₀ tp) (by decide : 2 ≠ 0))
  have p := tower_pos t 4
  unfold threshold
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (↑(t^890000:ℕ):ℝ))]

theorem pair_stability (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (i h : ℕ) :
    (↑(d*d:ℕ):ℝ)^2 * (((tower t 3)⁻¹)⁻¹*(blockTrack t i h*tower t 1164960)) ≤
      blockTrack t i h*tower t 1165010 := by
  have e := (block_δ big i).le.trans (block_base big i h)
  let M := tower t 1164960
  have m : 0 < M := tower_pos _ _
  have a : (↑(d*d:ℕ):ℝ) ≤ M := by
    have x := Nat.mul_le_mul dim dim
    rw [← pow_add] at x
    exact le_trans (Nat.cast_le.mpr x) (polynomial_le_tower big (by decide) _ (by decide))
  have b : tower t 3 ≤ M := by
    simpa only [pow_one] using
      (tower_raise big (by decide : 3 < 1164960) (by omega : 1 ≤ t))
  rw [inv_inv]
  calc
    _ ≤ M^2*(M*(blockTrack t i h*M)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a 2) (mul_le_mul_of_nonneg_right b
        (mul_nonneg e m.le)) (mul_nonneg (tower_pos _ _).le (mul_nonneg e m.le)) (sq_nonneg _)
    _ = blockTrack t i h * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tower_raise big (by decide) (by omega)) e

end BGT.Gap.Power.Rotations
