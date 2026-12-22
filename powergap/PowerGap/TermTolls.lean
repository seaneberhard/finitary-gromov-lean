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
    (↑(2^(u^806436):ℕ):ℝ)*termE u 806550 ≤ termE u 806520 ∧
    6*termE u 806520+2*termE u 807580 ≤ wordEps (u^806418) ∧
    2*termE u 806520+(2*termE u 807580+((2:ℝ)^(u^806490))⁻¹) ≤
      wordEps (101*u^806400) ∧
    (u^806490+3)*d ≤ d*u^806491 := by
  constructor
  · rw [Summand.tower_nat]
    exact tower_fraction big (by decide : 806436 < 806550)
      (by decide : 806520 < 806550) le_rfl
  have a := termE_mono big (by decide : 806490 ≤ 806520)
  have b := termE_mono big (by decide : 806490 ≤ 807580)
  have c := termE_gain big (by decide : 806418 < 806490) (by decide)
  have f := termE_pos u 806490
  refine ⟨?_,?_,?_⟩
  · change _ ≤ termE u 806418
    linarith only [a,b,c,f]
  · have g := Summand.step big (by decide : 806400 < 806418)
      (by decide : 101 ≤ 6000001)
    refine le_trans ?_ (wordEps_mono g)
    change 2*termE u 806520+(2*termE u 807580+termE u 806490) ≤ termE u 806418
    linarith only [a,b,c,f]
  rw [Nat.mul_comm]
  have v := Summand.step big (by decide : 806490 < 806491)
    (by decide : 4 ≤ 6000001)
  have w : 1 ≤ u^806490 := one_le_pow₀ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem termE_small (big : 6000001 ≤ u) :
    termE u 807580 ≤ 1 ∧ invPower u 72000000 ≤ 1 ∧
    2*termE u 807580 ≤ 1/2 ∧ 4*termE u 807580+4*termE u 807580 ≤ termE u 807120 ∧
    6*(4*termE u 807580)+2*termE u 807580+2*((2:ℝ)^(u^40))⁻¹ ≤ fixedR u ∧
    6*(4*termE u 807580)+2*termE u 807580+((2:ℝ)^(u^807240))⁻¹ ≤ termE u 807120 ∧
    termE u 40 ≤ 1/4 := by
  have v := termE_mono big (by decide : 40 ≤ 807580)
  have w := termE_mono big (by decide : 807240 ≤ 807580)
  have h := termE_gain big (by decide : 807120 < 807240) (by decide)
  have j := termE_gain big (by decide : 39 < 40) (by decide)
  have r : termE u 39 ≤ fixedR u := fixed_floor big _ (by omega)
  have p := termE_pos u 807580
  have m : termE u 40 ≤ 1/80000 := Summand.unit big (by decide)
  refine ⟨?_,(invPower_tiny big (by decide)).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [v,m]
  · linarith only [v,m]
  · linarith only [w,h,p]
  · change _+2*termE u 40 ≤ fixedR u
    linarith only [r,v,j,p]
  · change _+termE u 807240 ≤ termE u 807120
    linarith only [w,h,p]
  linarith only [m]

end Sketch
end BGT.Gap.Power.Rotations
