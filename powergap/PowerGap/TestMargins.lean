/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CountingBlock

/-! Numerical margins for adaptive testing. Every test allows a polynomial number of small errors and a full weak-block word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

def testCount (t : ℕ) := t^254700
def testLength (t : ℕ) := 2^(t^19700)
def testFactor (t : ℕ) := 2^(t^280730)
def testError (t : ℕ) := invPower t 300000
def testBias (t : ℕ) := invPower t 6425

theorem testFactor_pos (t : ℕ) : 0 < testFactor t := by unfold testFactor; positivity

theorem tests_gain (big : 6000001 ≤ t) :
    2^(3*t^535060) < testFactor t ^ testCount t := by
  rw [testCount,testFactor,← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h : 3*t^535060 < t^(535060+1) := by
    rw [pow_succ' t 535060]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 3 < t) (pow_pos (by omega : 0 < t) 535060)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

theorem tests_length (big : 6000001 ≤ t) (q j : ℕ) :
    testCount t * testLength t ≤ orbitLength t q j := by
  refine le_trans ?_ (orbit_floor t q j)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
  have e := polynomial_le_tower big (by decide : 254700 ≤ 10000000) 19700 (by decide)
  unfold tower at e
  have w : testCount t ≤ 2^(t^19700) := by unfold testCount; exact_mod_cast e
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [testLength,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by decide) (by decide))

theorem test_error_pos (big : 6000001 ≤ t) : 0 < testError t := invPower_pos big _

theorem test_bias_pos (big : 6000001 ≤ t) : 0 < testBias t := invPower_pos big _

theorem tests_move (big : 6000001 ≤ t) (small : m ≤ testCount t) :
    m*testError t ≤ testBias t / 24 := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (test_error_pos big).le).trans ?_
  change power t 254700 * invPower t 300000 ≤ invPower t 6425 / 24
  have e : power t 254700 * invPower t 300000 = invPower t 45300 := by
    rw [invPower,invPower,← div_eq_mul_inv,← one_div,
      div_eq_div_iff (power_pos big _).ne' (power_pos big _).ne',power_mul,one_mul]
  rw [e,le_div_iff₀ (by norm_num : (0:ℝ) < 24),mul_comm]
  exact invPower_gain big (by decide) (by norm_num)

theorem tests_net (big : 6000001 ≤ t) {d : ℝ} (p : 0 ≤ d) (le : d ≤ power t 300000)
    (j : ℕ) : √d*resolution t (j+1) ≤ testBias t / 24 := by
  have w : √d ≤ power t 300000 := by
    apply le_of_sq_le_sq _ (power_pos big _).le
    rw [Real.sq_sqrt p]
    exact le.trans (le_self_pow₀ (power_one big _) (by decide))
  have y : 24*power t 300000*power t 6425 ≤ tower t 4 := by
    rw [mul_assoc,power_mul]
    simpa only [Nat.cast_ofNat] using dyadic_fits big (300000+6425) 24 (by decide) (by decide)
  have v := (mul_le_mul_of_nonneg_right y (show 0 ≤ resolution t (j+1) from
    (dyadic_pos _ _).le)).trans_eq (resolution_step t j)
  have z : intermediate t j ≤ 1 := dyadic_small _ _
  refine (mul_le_mul_of_nonneg_right w (dyadic_pos _ _).le).trans ?_
  rw [testBias,le_div_iff₀ (by norm_num : (0:ℝ) < 24),invPower,← one_div,
    le_div_iff₀ (power_pos big _)]
  unfold resolution at v
  linarith only [v,z]

end Sketch
end BGT.Gap.Power.Rotations
