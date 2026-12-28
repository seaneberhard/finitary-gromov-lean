/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapBudget
public import PowerGap.FrontSixthHit

/-! A power of two for the logarithmic parameter, uniform over all seven levels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
structure Scale (t x : ℕ) extends Front.Base t x where
  many : 2000000000 ≤ t
  huge : 2^100000 ≤ x
  dyadic : ∃ k : ℕ, 2^k=x
  high : t^73407600 ≤ 2^x

theorem make_scale (big : 2000000000 ≤ t) (limit : 2^k ≤ t) (huge : 2^100000 ≤ k) :
    ∃ x, Scale t x := by
  let a := Nat.log 2 t+1
  have p : 0 < t := by omega
  have hi : 2^100000 ≤ a := huge.trans ((Nat.le_log_of_pow_le
    (by decide : 1 < 2) limit).trans (Nat.le_succ _))
  have z : 2^64 ≤ a := (Nat.pow_le_pow_right (by decide)
    (by decide : 64 ≤ 100000)).trans hi
  have small : a^14900000 ≤ t := (local_log_small z).trans
    (by unfold a; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 p.ne')
  have pos : 0 < a := by unfold a; omega
  let i := Nat.log 2 a
  let x := 2^(i+28)
  have upper : x ≤ a^2 := by
    unfold x
    rw [pow_add,sq a]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 pos.ne')
      ((by decide : 2^28 ≤ (2:ℕ)^64).trans z)
  have lower : a*73407600 ≤ x := by
    have w : a ≤ 2^(i+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le
    unfold x
    rw [show i+28=i+1+27 by omega,pow_add _ (i+1)]
    exact Nat.mul_le_mul w (by decide)
  have ax : a ≤ x := (Nat.le_mul_of_pos_right _ (by decide : 0 < 73407600)).trans lower
  have high : t^73407600 ≤ 2^x := by
    have w : t ≤ 2^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
    exact (Nat.pow_le_pow_left w _).trans
      ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by decide) lower))
  have xp : x^14900000 ≤ t^5 := by
    refine (Nat.pow_le_pow_left upper 14900000).trans ?_
    rw [← pow_mul,mul_comm 2 14900000,pow_mul]
    exact (Nat.pow_le_pow_left small 2).trans (Nat.pow_le_pow_right p (by decide))
  have h := (show 6000001 ≤ (2:ℕ)^64 by decide).trans (z.trans ax)
  exact ⟨x,⟨⟨by omega,h,xp,(Nat.pow_le_pow_right p (by decide : 5 ≤ 73407600)).trans high⟩,
    big,hi.trans ax,⟨i+28,rfl⟩,high⟩⟩

theorem Scale.small (s : Scale t x) (le : i ≤ 1490000) : x^i ≤ t := by
  apply (Nat.pow_le_pow_iff_left (by decide : (5:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by have := s.large; omega : 0 < x)
    (by omega : i*5 ≤ 14900000)).trans s.left

theorem Scale.xt (s : Scale t x) : x ≤ t :=
  (Nat.le_self_pow (by decide : (1:ℕ) ≠ 0) _).trans (s.small (by decide))

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
