/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermBit
public import PowerGap.StableRadii

/-! Check the costs at the start and the end of the double transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem end_tolls (big : 6000001 ≤ u) (d : ℕ) :
    (↑(2^(u^787036):ℕ):ℝ)*termE u 787150 ≤ termE u 787120 ∧
    6*termE u 787120+2*termE u 788180 ≤ wordEps (u^787018) ∧
    2*termE u 787120+(2*termE u 788180+((2:ℝ)^(u^787090))⁻¹) ≤
      wordEps (101*u^787000) ∧
    (u^787090+3)*d ≤ d*u^787091 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 787036 < 787150)
      (by decide : 787120 < 787150) le_rfl
  have a := termE_mono big (by decide : 787090 ≤ 787120)
  have b := termE_mono big (by decide : 787090 ≤ 788180)
  have c := termE_gain big (by decide : 787018 < 787090) (by decide)
  have f := termE_pos u 787090
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 787018
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 787000 < 787018)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 787120+(2*termE u 788180+termE u 787090) ≤ termE u 787018
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 787090 < 787091)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^787090 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 788180 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 788180 ≤ 1/2 ∧ 4*termE u 788180+4*termE u 788180 ≤ termE u 787720 ∧
    6*(4*termE u 788180)+2*termE u 788180+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 788180)+2*termE u 788180+((2:ℝ)^(u^787840))⁻¹ ≤ termE u 787720 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 788180)
  have w := termE_mono big (by decide : 787840 ≤ 788180)
  have h := termE_gain big (by decide : 787720 < 787840) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 788180
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 787840 ≤ termE u 787720
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations
