/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcBudget

/-! Quantitative budget at the translated inputs that occur in the conditioning argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

theorem arc_design_small (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ) * (tower t 1164810)⁻¹ ≤ invPower t 5000000 := by
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
  have q : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr hi
  refine (mul_le_mul_of_nonneg_right q (power_pos big _).le).trans ?_
  rw [power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

theorem arc_precision (big : 6000001 ≤ t) (hi : d ≤ t^3000001) :
    (d:ℝ)*(tower t 1164810)⁻¹ ≤ 1/32 ∧
      16*(((tower t 40)⁻¹)^2 + (d:ℝ)*(tower t 1164810)⁻¹) ≤ (invPower t 1898799)^2 := by
  have h := arc_design_small big hi
  have p : ((tower t 40)⁻¹)^2 ≤ invPower t 5000000 := by
    rw [inv_pow,invPower]
    exact (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (power_pos big _)).mpr
      ((polynomial_le_tower big (by decide) _ (by decide)).trans
        (le_self_pow₀ (tower_one _ _) (by decide)))
  refine ⟨h.trans ((invPower_tiny big (by decide)).trans (by norm_num)),?_⟩
  rw [sq (invPower t 1898799),invPower_mul]
  linarith only [h,p,invPower_gain big (by decide : 1898799+1898799 < 5000000)
    (by norm_num : (32:ℝ) ≤ 6000001)]

theorem arc_price (big : 6000001 ≤ t) (lo : 54 ≤ j) {d : ℕ} (dp : 0 < d) :
    (t^50+3)*2 ≤ d*t^(j-1) := by
  have tp : 0 < t := by omega
  have b := Nat.mul_le_mul_right (t^50) (show 8 ≤ t by omega)
  have h := pow_pos tp 50
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ dp)
  exact le_trans (by omega : (t^50+3)*2 ≤ t*t^50) ((pow_succ' _ _).symm.le.trans
    (Nat.pow_le_pow_right tp (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
