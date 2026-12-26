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
    (↑(2^(u^757586):ℕ):ℝ)*termE u 757630 ≤ termE u 757620 ∧
    6*termE u 757620+2*termE u 757740 ≤ wordEps (u^757568) ∧
    2*termE u 757620+(2*termE u 757740+((2:ℝ)^(u^757610))⁻¹) ≤
      wordEps (101*u^757550) ∧
    (u^757610+3)*d ≤ d*u^757611 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 757586 < 757630)
      (by decide : 757620 < 757630) le_rfl
  have a := termE_mono big (by decide : 757610 ≤ 757620)
  have b := termE_mono big (by decide : 757610 ≤ 757740)
  have c := termE_gain big (by decide : 757568 < 757610) (by decide)
  have f := termE_pos u 757610
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 757568
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 757550 < 757568)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 757620+(2*termE u 757740+termE u 757610) ≤ termE u 757568
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 757610 < 757611)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^757610 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 757740 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 757740 ≤ 1/2 ∧ 4*termE u 757740+4*termE u 757740 ≤ termE u 757700 ∧
    6*(4*termE u 757740)+2*termE u 757740+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 757740)+2*termE u 757740+((2:ℝ)^(u^757720))⁻¹ ≤ termE u 757700 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 757740)
  have w := termE_mono big (by decide : 757720 ≤ 757740)
  have h := termE_gain big (by decide : 757700 < 757720) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 757740
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 757720 ≤ termE u 757700
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations
