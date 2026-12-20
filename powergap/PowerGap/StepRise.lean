/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StepLocal
public import PowerGap.StairShell

/-! The first increase can save one quarter of the separation exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

variable [Finite I]

theorem step_rise {x H y d : ℕ} (big : 6000001 ≤ t) (small : 3*d+11 ≤ x)
    (large : d ≤ 184000) (heq : H = 2*d+10) (yeq : x = y+d)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (p : Ready big i h S R J K) (lawful : Design law Q q t i h S R J K)
    (frozen : ∀ X ∈ D, ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖)
    (fit : x+d+10 ≤ 3000001) :
    FeasibleOn law D q (coarseBlock t q) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : H ≤ z) : (↑(t^H:ℕ):ℝ)*invPower t z = invPower t (z-H) := by
    have a := scale_move big H (z-H)
    rwa [Nat.add_sub_of_le p] at a
  have v' := v.trans (invPower_mono big (by omega : x+d+10 ≤ y+y))
  refine ⟨invPower t (x+d+10),t^H,?_,v',by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · intro X hx size
    refine step_good p lawful (fun a ha => (frozen X hx a ha).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) ?_ ?_
    · exact inv_anti₀ (power_pos big _) (polynomial_le_tower big (by omega) _ (by decide))
    · exact size.trans ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4)).trans
        (invPower_gain big (by omega) (by norm_num)))
    refine le_trans ?_ (invPower_mono big fit)
    rw [invPower,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
    refine le_trans ?_ (polynomial_le_tower (k := 6000002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul p.dim (le_refl (t^3000001))
    rw [← pow_add] at e
    unfold dR power
    exact_mod_cast e
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ x+d+10-H)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (x+d+10+(x+d+10))-H)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^H))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-H+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
