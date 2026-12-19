/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningSafe
public import PowerGap.OrbitRestart

/-! A successful first ascent violates the proposed gap in the trace spectrum. -/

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

set_option exponentiation.threshold 1200000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 600001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

theorem arc_deficit (big : 600001 ≤ t) (lo : 235197 ≤ e) :
    arcThreshold t e ^ 2 < invPower t 67860 := by
  rw [arcThreshold,sq,invPower_mul]
  exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
    (invPower_gain big (by omega) (by norm_num))

theorem opening_wide_twelve (big : 600001 ≤ t) (q : ℕ) (step : j ≤ t^64860) :
    12*orbitLength t q j ≤ openingSpan t q := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 65001 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem opening_conflict (big : 600001 ≤ t) (lo : 235197 ≤ e)
    (one : 1 ∈ D) (step : j ≤ t^64860)
    (none : NoStart t e (D^openingSpan t q) J)
    (good : HigherStart t 21764 J (D^(6*orbitLength t q j))) : False := by
  have room := opening_wide_twelve big q step
  rcases good with ⟨V,v,hi,d⟩|⟨V,v,y,u⟩
  · rw [← pow_mul] at v
    have m := pow_subset_pow_right one (show 6*orbitLength t q j*2 ≤ openingSpan t q by omega) v
    exact (arc_deficit big lo).not_ge
      ((invPower_mono big (by decide)).trans (d.trans (none.upper V m hi)))
  have m := pow_subset_pow_right one (show 6*orbitLength t q j ≤ openingSpan t q by omega) v
  have g := (y.trans (Complex.abs_re_le_norm (ctau J (op V)))).trans (none.lower V m u)
  exact ((lt_mul_of_one_lt_left (invPower_pos big 21769)
    (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by decide : 21764+4 < 21769) (by norm_num))).not_ge g

end Sketch
end BGT.Gap.Power.Rotations
