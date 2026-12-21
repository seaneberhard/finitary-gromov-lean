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
    (↑(2^(u^887600):ℕ):ℝ)*termE u 889500 ≤ termE u 889000 ∧
    6*termE u 889000+2*termE u 904180 ≤ wordEps (u^887300) ∧
    2*termE u 889000+(2*termE u 904180+((2:ℝ)^(u^888500))⁻¹) ≤
      wordEps (101*u^887000) ∧
    (u^888500+3)*d ≤ d*u^888501 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 887600 < 889500)
      (by decide : 889000 < 889500) le_rfl
  have a := termE_mono big (by decide : 888500 ≤ 889000)
  have b := termE_mono big (by decide : 888500 ≤ 904180)
  have c := termE_gain big (by decide : 887300 < 888500) (by decide)
  have f := termE_pos u 888500
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 887300
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 887000 < 887300)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 889000+(2*termE u 904180+termE u 888500) ≤ termE u 887300
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 888500 < 888501)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^888500 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 904180 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 904180 ≤ 1/2 ∧ 4*termE u 904180+4*termE u 904180 ≤ termE u 899000 ∧
    6*(4*termE u 904180)+2*termE u 904180+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 904180)+2*termE u 904180+((2:ℝ)^(u^901000))⁻¹ ≤ termE u 899000 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 904180)
  have w := termE_mono big (by decide : 901000 ≤ 904180)
  have h := termE_gain big (by decide : 899000 < 901000) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 904180
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 901000 ≤ termE u 899000
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations
