/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscWindow
public import PowerGap.SampleCost

/-! A window with short length just above the two-thirds power of the long one pays for all bad phases. -/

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

set_option exponentiation.threshold 1200000
variable {t L : ℕ}

theorem arc_limit (p : 0 < L) (e : 0 ≤ ε) (l : (L:ℝ)*ε ≤ 1)
    (r : 10^30*((h:ℝ)+1)^3*(N:ℝ)^2 ≤ (L:ℝ)^3) :
    (44*(N:ℝ)/L)^2 * (144*arcDebit h N ε) ≤ (N:ℝ)/1000 := by
  have f : 0 < (L:ℝ) := by positivity
  have u := mul_le_mul r l (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  unfold arcDebit firstRate tol
  rw [div_pow]
  field_simp
  apply le_of_mul_le_mul_right _ f
  have k : 0 ≤ ((h:ℝ)+1)^3*(N:ℝ)^3*L*ε := by positivity
  have j : 0 ≤ (N:ℝ)*(L:ℝ)^3 := by positivity
  linarith only [v,k,j]

theorem arc_room (big : 600001 ≤ t) (r : 2*n + 14 ≤ 3*m) :
    10^30*((↑(t^2:ℕ):ℝ)+1)^3*(↑(t^n:ℕ):ℝ)^2 ≤ (↑(t^m:ℕ):ℝ)^3 := by
  have p : 600001 ≤ (t:ℝ) := by exact_mod_cast big
  have f : 8*10^30 ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p 8)
  have h : (t:ℝ)^2 + 1 ≤ 2*t^2 := by linarith only [one_le_pow₀ (by linarith : (1:ℝ) ≤ t) (n := 2)]
  simp only [Nat.cast_pow]
  have l : ((t:ℝ)^2+1)^3 ≤ (2*(t:ℝ)^2)^3 := pow_le_pow_left₀ (by positivity) h 3
  have g : 10^30*((t:ℝ)^2+1)^3 ≤ (t:ℝ)^14 := by
    linarith only [l,mul_le_mul_of_nonneg_right f (show 0 ≤ (t:ℝ)^6 by positivity)]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)
end Disc

end Sketch
end BGT.Gap.Power.Rotations
