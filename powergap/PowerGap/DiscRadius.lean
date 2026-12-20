/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscWindow
public import PowerGap.SampleCost

/-! A finite radius retaining at least half of every required moment while damping the discarded degrees. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

set_option exponentiation.threshold 25000000
variable {t L M : ℕ}

theorem radial_point (p : 0 < M) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ ρ^(2*M) ≤ 1/2 := by
  let x := 1/(2*(M:ℝ))
  have m : (1:ℝ) ≤ M := by exact_mod_cast p
  have q : 0 < x := by unfold x; positivity
  have b : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h : (M:ℝ)*x=1/2 := by unfold x; field_simp
  refine ⟨1-x,by linarith,by linarith,?_,?_⟩
  · have a := one_add_mul_le_pow (show -2 ≤ -x by linarith) M
    rw [sub_eq_add_neg]
    linarith only [a,h]
  have a : 2 ≤ (1+x)^(2*M) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ x) (2*M))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have r : 0 ≤ 1-x := by linarith
  have v := mul_le_mul_of_nonneg_left a (pow_nonneg r (2*M))
  rw [← mul_pow] at v
  have k : (1-x)*(1+x) ≤ 1 := by nlinarith
  linarith only [v,pow_le_one₀ (mul_nonneg r (by positivity)) k (n := 2*M)]

theorem radius_tail (p : 0 < M) (q : (100000000:ℕ) ≤ 2^h)
    (n : N ≤ 2^h) (r : (2*M)*(3*h) ≤ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol := by
  obtain ⟨a,u,v,l,k⟩ := radial_point p
  refine ⟨a,u,v,l,?_⟩
  have b : (N:ℝ) ≤ 2^h := by exact_mod_cast n
  have c : (100000000:ℝ) ≤ 2^h := by exact_mod_cast q
  have d : a^N ≤ (1/2)^(3*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) k _
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) d (by positivity) (by positivity)).trans ?_
  rw [Nat.mul_comm 3,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (pow_succ _ _).symm

end Disc

end Sketch
end BGT.Gap.Power.Rotations
