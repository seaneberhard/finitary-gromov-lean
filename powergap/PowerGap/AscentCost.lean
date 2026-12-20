/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreOdds

/-! An integer schedule for a factor of 1.999875 per round. At each rounding step the loss in cardinality is squared and multiplied by a fixed power of two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t j k n w z : ℕ}

def charges (t k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => 2*charges t k i+t^4

theorem charges_id (t k n : ℕ) : charges t k n+t^4 = 2^n*(k+t^4) := by
  induction n with
  | zero => simp [charges]
  | succ n ih => rw [charges,pow_succ' 2 n,mul_assoc,← ih]; omega

theorem charges_room (p : 0 < t) (lc : k+t^4 ≤ t^j) (nsmall : 2^n ≤ t^z)
    (lm : w ≤ n) : charges t k w+1 ≤ t^(z+j) := by
  have u : 1 ≤ t^4 := pow_pos p _
  refine (Nat.add_le_add_left u _).trans ?_
  rw [charges_id,pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) lm).trans nsmall) lc

def rounds (t w : ℕ) := ((Nat.log 2 (t^w)+1)*8000)/7999+1

theorem gain_block : (2:ℝ)^7999 ≤ (15999/8000:ℝ)^8000 := by
  have b := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -(1/16000)) 8000
  have h : (1/2:ℝ) ≤ (1 + -(1/16000:ℝ))^8000 := by
    refine le_trans ?_ b
    norm_num
  rw [show (15999/8000:ℝ) = (2:ℝ)*(1 + -(1/16000:ℝ)) by norm_num,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show 8000=7999+1 by decide,pow_succ (2:ℝ) 7999,mul_assoc,one_div,mul_inv_cancel₀ (by norm_num),mul_one]

theorem rounds_growth (t w : ℕ) :
    power t w < (15999/8000:ℝ)^rounds t w := by
  let a := Nat.log 2 (t^w)+1
  have h : power t w < (2:ℝ)^a := by
    unfold power a
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t^w)
  have b : a*8000 ≤ 7999*rounds t w := by unfold rounds a; omega
  apply lt_of_pow_lt_pow_left₀ 8000 (by positivity)
  refine (pow_lt_pow_left₀ h (by unfold power; positivity) (by decide : 8000 ≠ 0)).trans_le ?_
  rw [← pow_mul,← pow_mul,mul_comm (rounds t w),pow_mul _ 8000]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) gain_block _)

theorem rounds_length (big : 6000001 ≤ t) (fit : (w+42)*8000 ≤ z*7999) :
    2^rounds t w ≤ t^z := by
  let a := Nat.log 2 (t^w)
  have b : rounds t w * 7999 ≤ (a+2)*8000 := by
    unfold rounds
    rw [Nat.add_mul,Nat.one_mul]
    refine (Nat.add_le_add (Nat.div_mul_le_self ((a+1)*8000) 7999)
      (by decide : 7999 ≤ 8000)).trans_eq ?_
    ring
  have p : 0 < t := by omega
  have h : 2^(a+2) ≤ t^(w+42) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (pow_pos p w).ne')
      ((by decide : 2^2 ≤ 6000001^42).trans (Nat.pow_le_pow_left big 42))
  apply (Nat.pow_le_pow_iff_left (by decide : 7999 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide) b).trans ?_
  rw [pow_mul]
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right p fit

end Sketch
end BGT.Gap.Power.Rotations
