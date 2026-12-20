/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LiftPacking

/-! Choose the product length by rounding up the coarse radius divided by the squared fine radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

theorem choose_steps (hp : 0 < ρ) (ep : 0 < ε) (small : 2000000*ε ≤ 1) (near : ρ < ε) :
    ∃ n : ℕ, 0 < n ∧ 1000000*(n:ℝ)*ρ^2 ≤ 1 ∧ 1000000*ε^2 ≤ n*ρ^2 := by
  let n := ⌈ε/ρ^2⌉₊
  have y : 0 < ε/ρ^2 := by positivity
  have p : 0 < n := Nat.ceil_pos.mpr y
  have a := (div_le_iff₀ (by positivity : 0 < ρ^2)).mp (Nat.le_ceil (ε/ρ^2))
  have b : (n:ℝ)-1 < ε/ρ^2 := by linarith only [Nat.ceil_lt_add_one y.le]
  rw [lt_div_iff₀ (by positivity)] at b
  have l := pow_le_pow_left₀ hp.le near.le 2
  have c := mul_le_mul_of_nonneg_right small ep.le
  refine ⟨n,p,?_,?_⟩
  · unfold n at *
    linarith only [b,l,small,c,ep]
  unfold n
  linarith only [a,c,ep]

theorem scale_small (big : 6000001 ≤ t) : 2000000*invPower t 100 ≤ 1 := by
  have a := invPower_gain big (by decide : 1 < 100) (by norm_num : (4:ℝ) ≤ 6000001)
  linarith only [a,invPower_tiny big (by decide : 1 ≤ 1)]

theorem steps_fit (big : 6000001 ≤ t) (low : invPower t 371000 ≤ ρ)
    (small : 1000000*(n:ℝ)*ρ^2 ≤ 1) :
    n*(4*1+1) ≤ t^742001 := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq,invPower_mul,show 371000+371000 = 742000 by decide] at a
  have b : (n:ℝ)*invPower t 742000 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n),
      small,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ρ)]
  rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at b
  have d : n ≤ t^742000 := by unfold power at b; exact_mod_cast b
  rw [show 742001 = 742000+1 by decide,pow_succ]
  exact Nat.mul_le_mul d (by omega)

theorem scale_span {a b : ℕ} (big : 6000001 ≤ t) (ha : 1 ≤ a) (hb : b ≤ t) :
    invPower t a ≤ 2^(t^2)*invPower t b := by
  have b' : t^b ≤ (2:ℕ)^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le b).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  refine (invPower_tiny big ha).trans ((by norm_num : (1:ℝ)/6000001 ≤ 1).trans ?_)
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _)]
  unfold power
  exact_mod_cast b'

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
