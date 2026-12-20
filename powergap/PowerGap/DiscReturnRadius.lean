/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnSize
public import PowerGap.DiscRadius

/-! Choose a radius that damps the shorter truncation and retains the desired moments. -/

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

theorem return_radius (p : 0 < K) (d : K ≤ m) (x : (h+1)*m < N)
    (y : m+m < N) (n : 100000000*N ≤ 2^h) (r : (2*K)*(4*h) ≤ m) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^K ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
      Quiet N m h ρ (45*(N:ℝ)/b) := by
  obtain ⟨a,u,v,k,o⟩ := radial_point p
  have w : 100000000*(N:ℝ) ≤ 2^h := by exact_mod_cast n
  have s : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have f : (N:ℝ) ≤ 2^h := by linarith only [s,w]
  have g : 100000000 ≤ (2:ℝ)^h := by linarith only [s,w]
  have j : a^m ≤ (1/2)^(4*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) o _
  have t : (N:ℝ)^3*a^m ≤ tol := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) f 3) j (by positivity) (by positivity)).trans ?_
    rw [Nat.mul_comm 4,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (pow_succ _ _).symm
  refine ⟨a,u,v,k,?_,quiet_size (p.trans_le d) x y d u v o t
    (div_le_self (by positivity) (by exact_mod_cast l)) w⟩
  exact (mul_le_mul (pow_le_pow_right₀ s (by decide : 2 ≤ 3))
    (pow_le_pow_of_le_one u v (by omega : m ≤ N)) (by positivity) (by positivity)).trans t

set_option exponentiation.threshold 25000000
theorem return_scale {t : ℕ} (big : 6000001 ≤ t) (high : m+8 ≤ t) (b : ℕ) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^(t^m) ∧ (↑(t^(m+6):ℕ):ℝ)^2*ρ^(t^(m+6)) ≤ tol ∧
      Quiet (t^(m+6)) (t^(m+3)) (t^2) ρ (45*(↑(t^(m+6):ℕ):ℝ)/b) := by
  have p : 0 < t := by omega
  refine return_radius (by positivity) (Nat.pow_le_pow_right p (by omega)) ?_ ?_ ?_ ?_ l
  · have a : t^2+1 < t^3 := by
      have h := Nat.mul_le_mul_right (t^2) (show 3 ≤ t by omega)
      rw [pow_succ' t 2]
      have v : 0 < t^2 := by positivity
      omega
    rw [show m+6=3+(m+3) by omega,pow_add t 3]
    exact Nat.mul_lt_mul_of_pos_right a (by positivity)
  · rw [show m+6=3+(m+3) by omega,pow_add t 3,← two_mul]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : 2 < t) (Nat.le_self_pow (by decide) _))
      (by positivity)
  · have k : 100000000 ≤ t^2 := by
      exact le_trans (by decide) (Nat.pow_le_pow_left big 2)
    have u : t^(m+6+2) ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    rw [mul_comm]
    refine (Nat.mul_le_mul_left _ k).trans ?_
    rwa [← pow_add]
  rw [pow_add t m 3,pow_succ' t 2]
  exact (le_of_eq (by ring : 2*t^m*(4*t^2)=t^m*(8*t^2))).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
end Disc

end Sketch
end BGT.Gap.Power.Rotations
