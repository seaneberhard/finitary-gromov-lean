/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JointPowers

/-! The graph factor has dimension at most four to the power d. A small adjustment of the angular parameter pays for 256 graph copies per block of d ordinary factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E F α β : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a θ : ℝ} {s : Finset I} {f : I → E} {g : I → F} {k m : ℕ}
open scoped Classical

set_option exponentiation.threshold 21186000
variable {t d n r i j z : ℕ}

theorem blade_copies (size : r ≤ 2^(2*d)) :
    r^(256*t^j) ≤ 2^(512*(d*t^j)) := by
  refine (Nat.pow_le_pow_left size _).trans_eq ?_
  rw [← pow_mul]
  congr 1
  ring

theorem blade_angle (big : 2400001 ≤ t) (size : r ≤ 2^(2*d)) :
    (r:ℝ)^(256*t^j)*invPower t (i+16)^(2*(d*t^j)) ≤ invPower t i^(2*(d*t^j)) := by
  have a : (r:ℝ)^(256*t^j) ≤ power t 16^(2*(d*t^j)) := by
    have b : 2^(512*(d*t^j)) ≤ (t^16)^(2*(d*t^j)) := by
      rw [← pow_mul,← mul_assoc 16,show (16:ℕ)*2=32 by decide,
        show (512:ℕ)*(d*t^j) = 16*(32*(d*t^j)) by ring,pow_mul]
      exact Nat.pow_le_pow_left (by omega : 2^16 ≤ t) _
    unfold power
    exact_mod_cast (blade_copies size).trans b
  refine (mul_le_mul_of_nonneg_right a
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 16 = (power t 16)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem wedge_small (big : 2400001 ≤ t) (dp : 0 < d) (size : n ≤ d*t^1200000)
    (rank : r ≤ 2^(2*d)) (hi : 1 ≤ i) (hj : 1 ≤ j) (room : j+(i+i) = 1200001) :
    2*(((n+d*t^j-1).choose (d*t^j)*r^(256*t^j):ℕ):ℝ) *
      invPower t (i+16)^(2*(d*t^j)) ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((n+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(n+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add,room,pow_succ' t 1200000,mul_left_comm]
      refine le_trans (b := 16*(d*t^1200000)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp (show j ≤ 1200000 by omega))
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (Nat.ne_of_gt hj) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,mul_assoc (2*_:ℝ)]
  have b := invPower_pos big (i+16)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (blade_angle big rank) (by positivity) (by positivity)

theorem wedge_cost (big : 2400001 ≤ t) (dp : 0 < d) (dim : d ≤ t^1200000)
    (size : n ≤ d*t^1200000) (rank : r ≤ 2^(2*d)) (hj : j ≤ 1200000) :
    2*((n+d*t^j-1).choose (d*t^j)*r^(256*t^j)) ≤ 2^(d*t^(j+4)) := by
  rw [← Nat.mul_assoc]
  have c := angular_rectangle_cost big (by decide : 0 ≤ 2400000) hj dim dp size
  have w : 2 ≤ 4*t^0 := by simp
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans c) (blade_copies rank)).trans ?_
  rw [← pow_add,mul_left_comm 512,← mul_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rw [show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  have a := Nat.pow_le_pow_right (by omega : 0 < t) (show j ≤ j+3 by omega)
  have b := Nat.mul_le_mul_right (t^(j+3)) (by omega : 513 ≤ t)
  omega

theorem blade_gain (big : 2400001 ≤ t) (j d : ℕ) (enough : 2*(i+16) ≤ 256*z) :
    (invPower t z^d)^(256*t^j) ≤ invPower t (i+16)^(2*(d*t^j)) := by
  have p (a b : ℕ) : invPower t a ^ b = invPower t (a*b) := by
    rw [invPower,invPower,inv_pow,power,power,pow_mul]
    push_cast
    rfl
  rw [← pow_mul,p,p]
  apply invPower_mono big
  have q := Nat.mul_le_mul_right (d*t^j) enough
  refine le_trans ?_ (q.trans ?_) <;> exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
