/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TierRange
public import PowerGap.SamplingScale
public import PowerGap.WalshPad
public import PowerGap.WalshTags

/-! From weighted purity to the variance target. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem variance_target (big : 6000001 ≤ t) {d u : ℝ} (p : 0 < d)
    (small : d*u ≤ 10000000*(power t 530)⁻¹) :
    u ≤ (power t 3000521)⁻¹ * samplingScale (power t 3000001) d / 2 := by
  have w : (20000000:ℝ) ≤ power t 10 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 9 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (20000000:ℝ) ≤ 6000001*6000001).trans z
  have k : 2*(10000000*(power t 530)⁻¹) ≤ (power t 520)⁻¹ := by
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),
      one_mul,← power_mul t 10 520]
    exact mul_le_mul_of_nonneg_right (by linarith only [w]) (power_pos big _).le
  have y : (power t 3000521)⁻¹ * samplingScale (power t 3000001) d = (power t 520)⁻¹ / d := by
    rw [samplingScale,← mul_div_assoc,← power_mul t 520 3000001,mul_inv,
      mul_assoc,inv_mul_cancel₀ (power_pos big _).ne',mul_one]
  rw [y,le_div_iff₀ (by norm_num),le_div_iff₀ p]
  linarith only [small,k]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
