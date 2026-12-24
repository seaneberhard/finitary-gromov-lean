/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GapBudget
public import PowerGap.OrbitRestart

/-! Either outcome of the alternating graph argument contradicts a gap on the enlarged window. -/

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

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

theorem gap_threshold_room (rank : 1512379+(l+l) ≤ e+1) (level : 20 ≤ l)
    (sharp : 2*l ≤ min 510016 (max 2016 (min e 3000001-2234500+16))) :
    2*l+220+Rotations.splitAt e ≤ e := by
  have a : 2*Rotations.splitAt e ≤ e + 1511504 := by rw [splitAt_eq]; omega
  have h : 2*Rotations.splitAt e ≤ e + 1509399 ∨ 2400000 ≤ e := by clear a sharp level; rw [splitAt_eq]; omega
  omega

theorem gap_conflict (big : 6000001 ≤ t) (rank : 1512379+(l+l) ≤ e+1) (sharp : 2*l ≤ min 510016 (max 2016 (min e 3000001-2234500+16)))
    (one : 1 ∈ D) (step : j ≤ n) (level : 20 ≤ l)
    (none : GapAt t e l (D^gapSpan t q n) J)
    (good : HigherStart t (l-3) J (D^(6*orbitLength t q j))) : False := by
  have tight : arcThreshold t e ^ 2 < invPower t ((l-3+4+100)+(l-3+4+100)) := by
    rw [arcThreshold,sq,invPower_mul]
    exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by have := gap_threshold_room rank level sharp; omega) (by norm_num))
  have room := gap_wide_twelve big q step
  rcases good with ⟨V,v,hi,d⟩|⟨V,v,y,u⟩
  · rw [← pow_mul] at v
    have m := pow_subset_pow_right one (show 6*orbitLength t q j*2 ≤ gapSpan t q n by omega) v
    exact tight.not_ge
      (d.trans (none.upper V m hi))
  have m := pow_subset_pow_right one (show 6*orbitLength t q j ≤ gapSpan t q n by omega) v
  have g := (y.trans (Complex.abs_re_le_norm (ctau J (op V)))).trans (none.lower V m u)
  exact ((lt_mul_of_one_lt_left (invPower_pos big (l+2))
    (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega : (l-3)+4 < l+2) (by norm_num))).not_ge g

end Sketch
end BGT.Gap.Power.Rotations
