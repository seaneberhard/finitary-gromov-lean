/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulsePacking
public import PowerGap.SliceControl

/-! Packing with two digits in high dimension. -/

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
theorem slice_digit_window (big : 6000001 ≤ t) (e q j : ℕ) :
    orbitLength t q j * (16*(16^(t^807602))) * (digitRank t e*2) ≤ pulseLength t e q j := by
  have h : 2 ≤ digitBase t e := by
    unfold digitBase
    apply le_self_pow₀ (by decide)
    exact (pow_pos (by omega : 0 < t) _).ne'
  unfold pulseLength
  rw [pow_succ' 16 (t^811602)]
  have b : (16:ℕ)^(t^807602) ≤ 16^(t^811602) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ h)
  rw [show ∀ a b : ℕ, 3*(a*(2*b)) = 6*(b*a) by intros; ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))

theorem Design.slice_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 4550015 ≤ 2*e) (step : j ≤ t^816050) :
    SmallPacking (((relatives S R)^orbitLength t q j)^(16*(16^(t^807602))))
      (digitRank t e) 2 (tower t 816310)⁻¹ := by
  intro F u f
  rw [← pow_mul (relatives S R),← pow_mul] at u
  have w := u.trans (pow_subset_pow_right (Ready.has_one p) (slice_digit_window big e q j))
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big (reserveLevel p scale) scale.hi d.length step) F w ?_) ?_
  · intro V v W w ne
    exact (pulse_width big (reserveLevel p scale) scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)
  rw [digitRank]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
