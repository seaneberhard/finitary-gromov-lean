/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscWindow
public import PowerGap.SampleCost

/-! Accounting for the bad phases consumes at most three powers of the longer length against four powers of the short length. -/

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

set_option exponentiation.threshold 1200000
variable {t L M : ℕ}

theorem debit_limit (p : 0 < L) (e : 0 ≤ ε) (l : (L:ℝ)*ε ≤ 1)
    (r : 10^30*((h:ℝ)+1)^2*(N:ℝ)^3 ≤ (L:ℝ)^4) :
    (44*(N:ℝ)/L)^2 * (144*debit h N ε) ≤ (N:ℝ)/1000 := by
  have f : 0 < (L:ℝ) := by positivity
  have a : ((L:ℝ)*ε)^2 ≤ 1 := pow_le_one₀ (by positivity) l
  have u := mul_le_mul r a (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  unfold debit Rate tol
  rw [div_pow]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^2 by positivity)
  have k : 0 ≤ ((h:ℝ)+1)^2*(N:ℝ)^4*(L:ℝ)^2*ε^2 := by positivity
  have j : 0 ≤ (N:ℝ)*(L:ℝ)^4 := by positivity
  linarith only [v,k,j]

theorem debit_room (big : 600001 ≤ t) (r : 3*n + 12 ≤ 4*m) :
    10^30*((↑(t^2:ℕ):ℝ)+1)^2*(↑(t^n:ℕ):ℝ)^3 ≤ (↑(t^m:ℕ):ℝ)^4 := by
  have p : 600001 ≤ (t:ℝ) := by exact_mod_cast big
  have f : 4*10^30 ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p 8)
  have h : (t:ℝ)^2 + 1 ≤ 2*t^2 := by linarith only [one_le_pow₀ (by linarith : (1:ℝ) ≤ t) (n := 2)]
  simp only [Nat.cast_pow]
  have l : ((t:ℝ)^2+1)^2 ≤ (2*(t:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) h 2
  have g : 10^30*((t:ℝ)^2+1)^2 ≤ (t:ℝ)^12 := by
    linarith only [l,mul_le_mul_of_nonneg_right f (show 0 ≤ (t:ℝ)^4 by positivity)]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
