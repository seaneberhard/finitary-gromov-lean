/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningConflict
public import PowerGap.AdaptiveBudget

/-! Every word used to resolve the initial trace gap fits before the first long interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 451000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem span_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ openingSpan t q := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := opening_wide_twelve big q (Nat.zero_le _)
  omega

theorem opening_poly (big : 6000001 ≤ t) {k : ℕ} (h : k ≤ 6000001^2) :
    t^k ≤ (2:ℕ)^(t^20200) := by
  simpa only [orbitLength,mul_zero,zero_add,mul_one] using orbit_poly big 0 0 k h

theorem span_room (big : 6000001 ≤ t) (q : ℕ) :
    t^450000001*openingSpan t q ≤ orbitLength t q (t^1164410) := by
  have p : 0 < t := by omega
  have poly := opening_poly big (by decide : 451100364 ≤ (6000001:ℕ)^2)
  have room : t^20200+1+(5*t^1101502+t^20200)+(1+t^1164361) ≤ 5*t^1164410+t^20200 := by
    have a := Nat.pow_le_pow_right p (by decide : 20200 ≤ 1164361)
    have b := Nat.pow_le_pow_right p (by decide : 1101502 ≤ 1164361)
    have c : 8*t^1164361 ≤ t^1164410 :=
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ t)).trans
      ((pow_succ' t 1164361).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
    have r : 1 ≤ t^1164361 := Nat.one_le_pow _ _ p
    omega
  rw [openingSpan,orbitLength,orbitLength,openingPowers,arcLength]
  calc
    _ = ((t^451100364*2)*2^(5*t^1101502+t^20200)*(2*2^(t^1164361)))*(q+1) := by
        rw [show 451100364 = 450000001+1100363 by decide,pow_add t]
        ac_rfl
    _ ≤ ((2^(t^20200)*2)*2^(5*t^1101502+t^20200)*(2*2^(t^1164361)))*(q+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ poly)))
    _ ≤ _ := by
        rw [← pow_succ,← pow_add,← pow_succ',← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
