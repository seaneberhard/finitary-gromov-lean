/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreOdds

/-! An integer schedule for a factor of 1.999 per round. At each rounding step the loss in cardinality is squared and multiplied by a fixed power of two. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 4800000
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

def rounds (t w : ℕ) := 800*(Nat.log 2 (t^w)/799+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem rounds_growth (t w : ℕ) :
    power t w < (1999/1000:ℝ)^rounds t w := by
  let b := Nat.log 2 (t^w)/799+1
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t^w)
  have g : t^w < 2^(799*b) :=
    a.trans_le (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  change power t w < (1999/1000:ℝ)^(800*b)
  have u : power t w < (2:ℝ)^(799*b) := by unfold power; exact_mod_cast g
  refine u.trans_le ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem rounds_length (big : 2400001 ≤ t) (fit : (w+42)*800 ≤ z*799) :
    2^rounds t w ≤ t^z := by
  let b := Nat.log 2 (t^w)/799+1
  have p : 0 < t := by omega
  have a : 2^(799*b) ≤ t^(w+42) := by
    have k := Nat.pow_log_le_self 2 (pow_pos p w).ne'
    unfold b
    rw [mul_add,mul_one,pow_add,pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans k)
      ((by decide : 2^799 ≤ 2400001^42).trans (Nat.pow_le_pow_left big 42))
  apply (Nat.pow_le_pow_iff_left (by decide : 799 ≠ 0)).mp
  change (2^(800*b))^799 ≤ _
  rw [← pow_mul,show 800*b*799=799*b*800 by omega,pow_mul _ (799*b)]
  refine (Nat.pow_le_pow_left a _).trans ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right p fit

end Sketch
end BGT.Gap.Power.Rotations
