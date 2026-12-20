/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnRadius

/-! A prefix slightly beyond the square root pays for every nonlinear phase correction. -/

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

set_option exponentiation.threshold 25000000
variable {t L : ℕ}

theorem return_limit (p : 0 < L) (e : 0 ≤ ε) (l : (L:ℝ)*ε ≤ 1)
    (r : 10^30*((h:ℝ)+1)^4*(N:ℝ) ≤ (L:ℝ)^2) :
    45*(N:ℝ)/L * (2*(h:ℝ)+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000 := by
  have f : 0 < (L:ℝ) := by positivity
  have u := mul_le_mul r l (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  unfold arcDebit firstRate tol
  field_simp
  apply le_of_mul_le_mul_right _ f
  have k : 0 ≤ ((h:ℝ)+1)^4*(N:ℝ)^2*L*ε := by positivity
  have j : 0 ≤ (N:ℝ)*(L:ℝ)^2 := by positivity
  linarith only [v,k,j]

theorem return_room (big : 6000001 ≤ t) (r : n + 16 ≤ 2*m) :
    10^30*((↑(t^2:ℕ):ℝ)+1)^4*(↑(t^n:ℕ):ℝ) ≤ (↑(t^m:ℕ):ℝ)^2 := by
  have p : 6000001 ≤ (t:ℝ) := by exact_mod_cast big
  have f : 16*10^30 ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p 8)
  have h : (t:ℝ)^2 + 1 ≤ 2*t^2 := by linarith only [one_le_pow₀ (by linarith : (1:ℝ) ≤ t) (n := 2)]
  simp only [Nat.cast_pow]
  have l : ((t:ℝ)^2+1)^4 ≤ (2*(t:ℝ)^2)^4 := pow_le_pow_left₀ (by positivity) h 4
  have g : 10^30*((t:ℝ)^2+1)^4 ≤ (t:ℝ)^16 := by
    linarith only [l,mul_le_mul_of_nonneg_right f (show 0 ≤ (t:ℝ)^8 by positivity)]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)
end Disc

end Sketch
end BGT.Gap.Power.Rotations
