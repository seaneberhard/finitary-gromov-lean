/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairedErrors

/-! For short rows it suffices to retain a positive power saving after the rank contribution. The exceptional rank may exceed the square root of the dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

theorem rank_allowance {i j s : ℕ} {d r : ℝ} (big : 6000001 ≤ t)
    (dim : power t i ≤ d) (rk : r ≤ power t j) (rp : 0 ≤ r) (room : j+j < s+i) :
    squareRank r d ≤ power t s := by
  have p := (power_pos big _).trans_le dim
  have h : r+1 ≤ 2*power t j := by linarith only [rk,power_one big j]
  rw [squareRank,← div_eq_mul_inv,div_le_iff₀ p]
  have u := power_gain big room (by norm_num : (16:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul] at u
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_left dim (power_pos big _).le))
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

theorem room_for_loops (big : 6000001 ≤ t)
    {i s h u : ℕ} {d r : ℝ} (hi : power t i ≤ d) (lo : r ≤ power t u)
    (room : h*4+s*2+u < i) :
    ((power t s)^2*power t h) * (2*(2*(4*(power t h*(1024*power t h^2*(r+1)*d⁻¹))))) ≤
      1/2 := by
  have p := (power_pos big _).trans_le hi
  have room' : r+1 ≤ 2*power t u := by
    linarith only [lo,power_one big u]
  have hp := power_pos big h
  have sp := power_pos big s
  have a : (power t h)^4 = power t (h*4) := by simp only [power,Nat.cast_pow,pow_mul]
  have b : (power t s)^2 = power t (s*2) := by simp only [power,Nat.cast_pow,pow_mul]
  have w := power_gain big room (by norm_num : (65536:ℝ) ≤ 6000001)
  rw [← power_mul,← power_mul,← a,← b] at w
  apply le_of_mul_le_mul_right _ p
  simp only [mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  linarith only [w,hi,mul_le_mul_of_nonneg_left room'
    (show 0 ≤ 32768*(power t h)^4*(power t s)^2 by positivity)]

variable [Nontrivial E]

theorem relaxed_errors {i h l u : ℕ} (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (a : MomentLaw law t Q J K) (rev : Reversible law) (s : ScalarList J K)
    (x : ‖X‖ ≤ 1) (z : ‖Z‖ ≤ 1) (small : 10*t^h+17 ≤ momentOrder t (finrank ℝ E))
    (hi : power t i ≤ dR E)
    (lo : squareRank (dR Q) (dR E) ≤ power t u)
    (room : h*4+l*2+u < i) :
    law.mean (scaledErrors t h l (units4 J K) X Z) ≤ 1/2 := by
  unfold scaledErrors
  rw [weighted_mean]
  refine le_trans ?_ (room_for_loops big hi lo room)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (power_pos big _).le)
  unfold bothErrors
  rw [Law.mean_add,rev,two_mul]
  have fit : (1:ℝ)^2 ≤ dR E := (one_pow _).le.trans ((power_one big _).trans hi)
  simpa only [inv_one,power] using add_le_add (fast_expectation big dim a s x z small le_rfl fit)
    (fast_expectation big dim a s z x small le_rfl fit)

end Sketch
end BGT.Gap.Power.Rotations
