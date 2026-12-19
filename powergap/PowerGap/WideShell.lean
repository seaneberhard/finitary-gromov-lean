/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShellCost

/-! A shorter product controls the first amplification even when the mixing tolerance is larger than the squared separation. -/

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
variable {t : ℕ} {big : 600001 ≤ t}
set_option exponentiation.threshold 1200000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem million_shift {a b : ℕ} (big : 600001 ≤ t) (l : a+2 ≤ b) :
    1000000*invPower t b ≤ invPower t a := by
  have u := invPower_gain big (show a+1 < b by omega) (by norm_num : (1000:ℝ) ≤ 600001)
  have v := invPower_gain big (show a < a+1 by omega) (by norm_num : (1000:ℝ) ≤ 600001)
  linarith only [u,v]

theorem scale_move (big : 600001 ≤ t) (a b : ℕ) :
    power t a * invPower t (a+b) = invPower t b := by
  rw [invPower,← power_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]

omit [DecidableEq (Rot E)] in
theorem wide_shell (big : 600001 ≤ t) (low : invPower t 34240 ≤ ρ)
    (high : ρ < invPower t 23250) (mix : Mixes law (invPower t 46500)) (q : ℕ) :
    Feasible law q (t^22200*(4*q+1)) ρ (invPower t 23250) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  refine ⟨invPower t 46500,t^22200,mix,v,by positivity,?_,?_,?_,le_rfl⟩
  · rw [mul_assoc]
    change 1000000*(power t 22200*invPower t (22200+24300)) ≤ 1
    rw [scale_move big]
    exact (million_shift big (by decide : 0+2 ≤ 24300)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul]
    change 1000000*(power t 22200*invPower t (22200+70800)) ≤ _
    rw [scale_move big]
    exact (million_shift big (by decide : 68480+2 ≤ 70800)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (power_pos big 22200).le
  change power t 22200*invPower t (22200+46280) ≤ _ at a
  rw [scale_move big] at a
  exact (million_shift big (by decide : 46280+2 ≤ 46500)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
