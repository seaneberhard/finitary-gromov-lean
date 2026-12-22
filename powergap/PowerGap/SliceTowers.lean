/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulsePacking

/-! Room for a polynomial threshold and exponentially precise comparisons. -/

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
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_tower {x y : ℝ} {k f g : ℕ} (big : 6000001 ≤ t)
    (a : x ≤ tower t 12) (b : y ≤ tower t 12) (p : 0 ≤ y)
    (lo : 14 ≤ f) (hi : f+2 ≤ g) (u : k ≤ t) :
    x * (tower t g)⁻¹ * y ≤ ((tower t f)⁻¹)^k := by
  rw [mul_right_comm,← div_eq_mul_inv,inv_pow,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact tower_times big (tower_times big a b (by decide : 12 < 13) (by decide) p)
    (tower_raise big (show f < f+1 by omega) u) (by omega) (by omega)
    (pow_nonneg (tower_pos _ _).le _)

theorem slice_poly (big : 6000001 ≤ t) :
    power t 18000000 ≤ tower t 6 := by
  rw [show 18000000 = 9000000+9000000 by decide,← power_mul]
  have e : power t 9000000 ≤ tower t 4 := polynomial_le_tower big (by decide) 4 (by decide)
  exact tower_times big e e (by decide) (by decide) (power_pos big _).le

theorem slice_dimension (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    4*(d:ℝ) ≤ (power t 18000000)^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ power t 3000001
    from Nat.cast_le.mpr dim) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [sq,power_mul]
  exact power_gain big (by decide) (by norm_num)

theorem slice_uncertainty (big : 6000001 ≤ t) {x : ℝ} (p : 0 ≤ x)
    (dim : x ≤ tower t 6) :
    8*x^6*(tower t 852810)⁻¹*(power t 18000000)^2 ≤ ((tower t 852710)⁻¹)^4 ∧
    x^8*(tower t 852810)⁻¹*(power t 18000000)^4 ≤ ((tower t 852710)⁻¹)^4 ∧
    2*(tower t 852910)⁻¹*(power t 18000000)^2 ≤ ((tower t 852710)⁻¹)^2 := by
  have a : 8*x^6 ≤ tower t 12 := tower_times big (tower_up big 6 (by decide) (by norm_num))
    (tower_steps big dim (by decide : 6 < 8) (by omega) p) (by decide) (by decide)
    (pow_nonneg p _)
  have b := slice_poly big
  have c := (power_pos big 18000000).le
  refine ⟨slice_tower big a (tower_steps big b (by decide) (by omega) c)
    (pow_nonneg c _) (by decide) (by decide) (by omega), ?_, ?_⟩
  · exact slice_tower big (tower_steps big dim (by decide) (by omega) p)
      (tower_steps big b (by decide) (by omega) c) (pow_nonneg c _)
      (by decide) (by decide) (by omega)
  exact slice_tower big (tower_up big _ (by decide) (by norm_num))
    (tower_steps big b (by decide) (by omega) c) (pow_nonneg c _)
    (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
