/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermTolls

/-! The two available precisions cover the spectral correction and the change of norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem terminal_adjust_room (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (blocks : b ≤ u^3000001) (lim : x ≤ termE u 787420) :
    (d:ℝ)^2*((invPower u 6000000)⁻¹*x) ≤ termE u 787168 ∧
    (b+1:ℝ)*(2*termE u 787168) ≤ 1/2 ∧
    x+termE u 787180+4*(b+1:ℝ)*termE u 787168 ≤ termE u 787150 := by
  have f : (d:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr dim
  have v : (b:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr blocks
  have z := power_one big 3000001
  have bd : (b+1:ℝ) ≤ 2*power u 3000001 := by linarith only [v,z]
  have w := terminal_inter big (by decide : 4 ≤ 787151)
    (by decide : 787151 < 787168) 3000001 (by decide)
  have w' : 4*((b:ℝ)+1)*termE u 787168 ≤ termE u 787151 :=
    (mul_le_mul_of_nonneg_right (by linarith only [bd,z] :
      4*((b:ℝ)+1) ≤ 100*power u 3000001) (termE_pos _ _).le).trans w
  refine ⟨?_,?_,?_⟩
  · rw [invPower,inv_inv,← mul_assoc]
    have r : (d:ℝ)^2*power u 6000000 ≤ 100*power u 12000002 := by
      have m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) f 2)
        (power_pos big 6000000).le
      rw [sq (power _ _),power_mul,power_mul] at m
      exact m.trans (le_mul_of_one_le_left (power_pos big _).le (by norm_num))
    refine (mul_le_mul_of_nonneg_left lim
      (mul_nonneg (sq_nonneg _) (power_pos big _).le)).trans ?_
    exact (mul_le_mul_of_nonneg_right r (termE_pos _ _).le).trans
      (terminal_inter big (by decide) (by decide) _ (by decide))
  · have a : termE u 787151 ≤ 1/80000 := Summand.unit big (by decide)
    linarith only [a,w']
  linarith only [w',lim,termE_pos u 787151,termE_mono big (by decide : 787151 ≤ 787420),
    termE_mono big (by decide : 787151 ≤ 787180),
    termE_gain big (by decide : 787150 < 787151) (by decide)]

theorem terminal_conjugates (big : 6000001 ≤ u) (p : 0 ≤ x) (dim : x ≤ power u 3000001) :
    √x*(2*fixedS u) ≤ invPower u 72000000 := by
  have h : fixedS u ≤ fixedR u := by
    change intermediate u (u^32) ≤ resolution u (u^32)
    rw [← inter_step]
    exact le_mul_of_one_le_left (dyadic_pos _ _).le (tower_one _ _)
  have w := (fixed_columns big p dim).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num))
    (sqrt_nonneg _)).trans (w.trans ?_)
  change termE u 25 ≤ invPower u 72000000
  linarith only [termE_pos u 25,termE_power big (by decide : 72000000 ≤ 120000000)
    (by decide : 4 ≤ 25)]

end Sketch
end BGT.Gap.Power.Rotations
