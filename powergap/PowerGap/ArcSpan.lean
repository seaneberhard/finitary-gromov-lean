/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommonGuard
public import PowerGap.GapSpan

/-! A common reserve for the conjugated powers and all the words used to round products. -/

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

def arcReach (t L : ℕ) := L*(t^3000006)

theorem arc_slack (big : 6000001 ≤ t) :
    t^3000006 * (coreM t * coreH t) ≤ arcLength t := by
  have v := polynomial_le_tower big (by decide : 3000006 ≤ 10000000) 4 (by decide)
  unfold tower at v
  have z : t^3000006 ≤ 2^(t^4) := by exact_mod_cast v
  refine (Nat.mul_le_mul_right _ z).trans ?_
  rw [coreM,coreH,arcLength,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := power_add (by omega : 2 ≤ t) (by decide : 45 < 61) (by decide : 60 < 61)
  exact (Nat.add_le_add_left h _).trans (power_add (by omega) (by decide) (by decide))

variable [Finite I] [DecidableEq (Rot E)]

theorem Ready.arc_access (p : Ready big i h S R J K) (q : ℕ) (step : j ≤ n) :
    CoreAccess ((relatives S R)^gapSpan t q n) J (coreH t) (coreM t)
      ((relatives S R)^arcReach t (orbitLength t q j)) := by
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro u hu
  have f := pow_mem_pow (n := u) w
  rw [← pow_mul] at f
  refine pow_subset_pow_right (Ready.has_one p) ?_ f
  unfold arcReach gapSpan
  have f₁ : k*u ≤ coreM t*(2*coreH t) := Nat.mul_le_mul hk (by simpa using hu)
  have f₂ : t^3000006*(k*u) ≤ 2*arcLength t := by
    refine (Nat.mul_le_mul_left _ f₁).trans ?_
    rw [mul_left_comm (coreM t),mul_left_comm (t^3000006)]
    exact Nat.mul_le_mul_left _ (arc_slack big)
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul ((length_mono t q step).trans (Nat.le_mul_of_pos_left _ (by decide)))
    (f₂.trans (Nat.le_mul_of_pos_left _ (by have := openingPowers_two big;omega)))

end Sketch
end BGT.Gap.Power.Rotations
