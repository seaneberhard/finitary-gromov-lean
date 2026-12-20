/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairSample

/-! The original tensor is nearly fixed at a precision that pays for the full array of coordinates. The probe record uses fewer than the available bits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t j d i h : ℕ}

theorem tower_mono (big : 6000001 ≤ t) {a b : ℕ} (ab : a ≤ b) :
    tower t a ≤ tower t b :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) ab)

theorem array_size (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (ord : j ≤ t^1164730) :
    (d:ℝ)^j ≤ tower t 1164740 := by
  refine (pow_le_pow_left₀ (by positivity) (strong_dim big dim 3 (by decide)) j).trans ?_
  refine (pow_le_pow_right₀ (tower_one _ _) ord).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))

theorem sample_change_cost (big : 6000001 ≤ t) (dim : d ≤ t^3000001) (ord : j ≤ t^1164730)
    {ε : ℝ} (small : ε ≤ (tower t 1164750)⁻¹) :
    ((d:ℝ)^j)^2 * (ε + (d:ℝ)^j*j*(tower t 1164750)⁻¹) ≤ (tower t 4)⁻¹ := by
  let R := tower t 1164740
  have p : 1 ≤ R := tower_one _ _
  have k : 2 ≤ R := le_trans (by norm_num) (tower_big big 1164740 (by decide))
  have c : tower t 4 ≤ R := tower_mono big (by decide)
  have a : (d:ℝ)^j ≤ R := array_size big dim ord
  have b : (j:ℝ) ≤ R :=
    (Nat.cast_le.mpr ord).trans (polynomial_le_tower big (by decide) _ (by decide))
  have z := tower_pos t 1164750
  have z' := tower_pos t 4
  have r : 0 < R := by linarith
  have m : (d:ℝ)^j*j ≤ R^2 :=
    (mul_le_mul a b (by positivity) r.le).trans_eq (sq _).symm
  calc
    _ ≤ ((d:ℝ)^j)^2 * ((tower t 1164750)⁻¹ + R^2*(tower t 1164750)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add small
        (mul_le_mul_of_nonneg_right m (by positivity))) (by positivity)
    _ ≤ R^2*((tower t 1164750)⁻¹ + R^2*(tower t 1164750)⁻¹) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 2) (by positivity)
    _ ≤ R^5*(tower t 1164750)⁻¹ := by
      rw [← one_add_mul,← mul_assoc]
      have q : 1+R^2 ≤ R^3 := by
        nlinarith only [one_le_pow₀ p (n := 2),mul_le_mul_of_nonneg_right k (sq_nonneg R)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (pow_add R 2 3).symm)
        (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ z z',one_mul]
      exact (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ R^5)).trans
        ((pow_succ R 5).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem probe_cost (big : 6000001 ≤ t) (ord : j ≤ t^1164730) :
    (t^9+3)*((j*t^674000)*d) ≤ d*t^1899968 := by
  have tp : 1 ≤ t := by omega
  have a : t^9+3 ≤ t^10 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [← mul_assoc, mul_comm _ d]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul a (Nat.mul_le_mul_right _ ord)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem probe_cost_pair {m : ℕ} (big : 6000001 ≤ t) (ord : j*t^m ≤ t^1899939) :
    (t^9+3)*((j*t^m)*d) ≤ d*t^1899968 := by
  have tp : 1 ≤ t := by omega
  have a : t^9+3 ≤ t^10 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [← mul_assoc, mul_comm _ d]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul a ord).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by decide)

theorem test_small (big : 6000001 ≤ t) (hi : i < stageCount t) (h₀ : h ≤ 2) :
    blockTrack t i h*tower t 1164960 ≤ (tower t 1164750)⁻¹ := by
  let B := tower t 1165035
  have bp : 1 ≤ B := tower_one _ _
  have p := (block_δ big i).le.trans (block_base big i h)
  have a := stepError_hold (le_trans (by norm_num) (tower_big big 1165035 (by decide)))
    (block_δ big i).le (block_limit big i) h₀
  have b : 20*B^6*blockTrack t i h ≤ 1 :=
    a.2.trans ((stageCount_range big hi).2.trans (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_assoc,mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ p).trans b
  calc
    _ ≤ B*B := mul_le_mul (tower_mono big (by decide)) (tower_mono big (by decide))
      (tower_pos _ _).le (zero_le_one.trans bp)
    _ ≤ B^6 := by rw [← sq]; exact pow_le_pow_right₀ bp (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations
