/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayAscent

/-! A trace lower bound seeds the projected score. The loss requires only first-power accuracy in the trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

theorem ray_seed [Nontrivial E] (P : Submodule ℝ E) (h : a.Nonempty)
    (s : ∀ X ∈ a, u ≤ tau (op X)) :
    u ≤ ‖frame (rayMean P a)‖ + exceptionalRatio P := by
  have q := le_expect h s
  rw [mean_trace] at q
  have j := inner_estimate (frame (rayMean P a)) (frame_unit (1 : Rot E)).le
  rw [real_inner_comm,frame_inner,adj_op_inv,inv_one,map_one,one_mul] at j
  have f := (proj_thin P _ (small_rotMean h)).trans
    (show dR P * (dR E)⁻¹ ≤ exceptionalRatio P from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (dR_nonneg _)))
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one,map_sub] at j
  rw [rayMean,show Pᗮ.starProjection = 1 - P.starProjection from P.starProjection_orthogonal,
    mul_sub,mul_one]
  linarith only [q,(abs_le.mp j).2,(abs_le.mp f).2]

theorem ray_start [Nontrivial E] {b : ℕ} (big : 600001 ≤ t)
    (h : a.Nonempty) (s : ∀ X ∈ a, invPower t b ≤ tau (op X))
    (small : exceptionalRatio P ≤ invPower t (b+4)) :
    invPower t (b+b+1) ≤ rayScore P a := by
  have p := ray_seed P h s
  have f := small.trans (invPower_mono big (by omega : b+1 ≤ b+4))
  have k := invPower_gain (c := 2) big (by omega : b < b+1) (by norm_num)
  have l : invPower t b ≤ 2*‖frame (rayMean P a)‖ := by linarith only [p,f,k]
  have z := pow_le_pow_left₀ (invPower_pos big b).le l 2
  rw [sq,invPower_mul,mul_pow] at z
  have g := invPower_gain (c := 4) big (by omega : b+b < b+b+1) (by norm_num)
  unfold rayScore
  linarith only [z,g]

theorem ray_slack {b i : ℕ} (big : 600001 ≤ t) (lo : 3 ≤ i)
    (small : exceptionalRatio P ≤ invPower t (b+4))
    (seed : invPower t (b+b+1) ≤ rayScore P a) (test : rayScore P a < invPower t i) :
    10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a := by
  let m := rayScore P a
  let p := exceptionalRatio P
  have h : 0 ≤ m := (invPower_pos big _).le.trans seed
  have ep : 0 ≤ p := (sq_nonneg _).trans (ray_ratio _)
  have v : p^2 ≤ invPower t ((b+4)+(b+4)) := by
    rw [← invPower_mul,← sq]
    exact pow_le_pow_left₀ ep small 2
  have k : (600001:ℝ)^2*invPower t (b+4+(b+4)) ≤ invPower t (b+b+1) := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : b+b+2 < b+4+(b+4))
      (by norm_num)) (by norm_num : (0:ℝ) ≤ 600001)).trans
        (invPower_gain big (by omega) (by norm_num))
  have q : (600001:ℝ)^2*invPower t i ≤ 1 := by
    rw [sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (invPower_gain big (by omega : 1 < i) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 600001)).trans ?_
    exact (invPower_gain big (by decide : 0 < 1) (by norm_num)).trans_eq (by simp [invPower,power])
  have g : (600001:ℝ)^2*m ≤ 1 :=
    (mul_le_mul_of_nonneg_left test.le (by norm_num : (0:ℝ) ≤ 600001^2)).trans q
  have u : (600001:ℝ)^2*p^2 ≤ m :=
    ((mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans k).trans seed
  change 10^10*(m+p)^2 ≤ m
  linarith only [h,mul_le_mul_of_nonneg_right g h,u,sq_nonneg (m-p)]

end Sketch
end BGT.Gap.Power.Rotations
