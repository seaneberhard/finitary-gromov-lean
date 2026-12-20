/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnSet

/-! An explicit damping and height budget for the first-return argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H : ℝ}

theorem quiet_size (pos : 0 < m) (room : (h+1)*m < N) (extra : m+m < N)
    (long : K ≤ m) (low : 0 ≤ ρ) (hi : ρ ≤ 1)
    (mid : ρ^(2*K) ≤ 1/2) (tail : (N:ℝ)^3 * ρ^m ≤ tol)
    (tall : H ≤ 45*N) (grid : 100000000*(N:ℝ) ≤ 2^h) :
    Quiet N m h ρ H := by
  have x : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have y : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have z : (K:ℝ) ≤ N := by exact_mod_cast (by omega : K ≤ N)
  have b : (m:ℝ)^2 + 1 ≤ 2*(N:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) y 2,one_le_pow₀ x (n := 2)]
  have l : (N:ℝ)^2*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x (by decide : 2 ≤ 3)) (by positivity)).trans tail
  have f : (N:ℝ)*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ x (by decide : 2 ≠ 0)) (by positivity)).trans l
  have a := mul_le_mul_of_nonneg_right b (pow_nonneg low m)
  have c : (2*H+1)*((m:ℝ)^2+1) ≤ (91*(N:ℝ))*(2*(N:ℝ)^2) :=
    mul_le_mul (by linarith only [tall,x]) b (by positivity) (by positivity)
  unfold tol at tail l f
  refine ⟨pos,room,extra,?_,by linarith only [f],?_,by linarith only [a,l],by linarith only [tall,grid,x]⟩
  · have s := one_add_mul_le_pow (show -2 ≤ ρ-1 by linarith) (2*K)
    rw [show 1 + (ρ-1) = ρ by ring, Nat.cast_mul,Nat.cast_ofNat] at s
    have r := mul_le_mul_of_nonneg_right z (show 0 ≤ 1-ρ by linarith)
    have p : 3*ρ^m + ρ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le x)
      linarith only [f,s,mid,r]
    nlinarith only [p,mul_le_of_le_one_right low hi]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg low m),tail]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
