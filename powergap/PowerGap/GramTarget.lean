/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramParameters
public import PowerGap.SamplingScale
public import PowerGap.WalshPad
public import PowerGap.WalshTags

/-! Transfer the generating-function estimate to the deterministic error and padding scales. -/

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

set_option exponentiation.threshold 1200000
variable {t d j k l m a : ℕ}

theorem variance_target (big : 600001 ≤ t) {d u : ℝ} (p : 0 < d)
    (small : d*u ≤ 10000000*(power t 530)⁻¹) :
    u ≤ (power t 300520)⁻¹ * samplingScale (power t 300000) d / 2 := by
  have w : (20000000:ℝ) ≤ power t 10 := by
    have z := mul_le_mul (power_big big 1 le_rfl) (power_big big 9 (by decide))
      (by norm_num) (power_pos big _).le
    rw [power_mul] at z
    exact (by norm_num : (20000000:ℝ) ≤ 600001*600001).trans z
  have k : 2*(10000000*(power t 530)⁻¹) ≤ (power t 520)⁻¹ := by
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (power_pos big _) (power_pos big _),
      one_mul,← power_mul t 10 520]
    exact mul_le_mul_of_nonneg_right (by linarith only [w]) (power_pos big _).le
  have y : (power t 300520)⁻¹ * samplingScale (power t 300000) d = (power t 520)⁻¹ / d := by
    rw [samplingScale,← mul_div_assoc,← power_mul t 520 300000,mul_inv,
      mul_assoc,inv_mul_cancel₀ (power_pos big _).ne',mul_one]
  rw [y,le_div_iff₀ (by norm_num),le_div_iff₀ p]
  linarith only [small,k]

omit [DecidableEq I] in
theorem pad_target (big : 600001 ≤ t) {D : Type} [Fintype D] [Nonempty D] {M : Type}
    [Fintype M] [Nonempty M] (ord : Fintype.card I ≤ t^l) (rg : Range l m k)
    (dim : t^k ≤ Fintype.card D) :
    (Fintype.card I:ℝ)*(2 / Fintype.card (M × (WalshBits D → Bool))) ≤ 1/2 := by
  have x := rg.order
  have y := rg.dim
  have a : 4*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ((pow_succ' t l).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by omega : l+1 ≤ k)).trans (dim.trans
        ((bits_fit _).le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have g : (4:ℝ)*Fintype.card I ≤ Fintype.card (M × (WalshBits D → Bool)) := by exact_mod_cast a
  linarith only [g]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
